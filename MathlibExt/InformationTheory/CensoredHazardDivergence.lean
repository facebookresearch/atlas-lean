/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real

private abbrev Haz := List (ℝ × ℝ)
private def censorMass (p q : ℝ) : Haz → Haz
  | [] => [(p,q)]
  | a::t => (p*a.1,q*a.2)::censorMass (p*(1-a.1)) (q*(1-a.2)) t
private noncomputable def increment (p q : ℝ) := p*log (p/q)+(1-p)*log ((1-p)/(1-q))
private noncomputable def budget : Haz → ℝ
  | [] => 0
  | a::t => increment a.1 a.2+(1-a.1)*budget t
private def valid (l : Haz) := ∀ z ∈ l, z.1 ∈ Set.Ioo 0 1 ∧ z.2 ∈ Set.Ioo 0 1

private lemma increment_pos {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 ≤ increment p q ∧ (increment p q=0 ↔ p=q) := by
  have atom (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      0 ≤ x*log (x/y)-x+y ∧ (x*log (x/y)-x+y=0 ↔ x=y) := by
    have e : x*log (x/y)-x+y = x*(y/x-1-log (y/x)) := by
      rw [log_div hx.ne' hy.ne',log_div hy.ne' hx.ne']; field_simp; ring
    rw [e]; constructor
    · exact mul_nonneg hx.le (sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos hy hx)))
    · constructor
      · intro h; by_contra ne
        have d : y/x≠1 := fun eq => ne ((div_eq_one_iff_eq hx.ne').mp eq).symm
        exact (mul_pos hx (sub_pos.mpr (log_lt_sub_one_of_pos (div_pos hy hx) d))).ne' h
      · rintro rfl; simp [hx.ne']
  have h₁ := atom p q hp.1 hq.1; have h₂ := atom (1-p) (1-q) (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  dsimp [increment]; refine ⟨by linarith only [h₁.1,h₂.1],⟨?_,?_⟩⟩
  · intro e; exact h₁.2.mp (by linarith only [e,h₁.1,h₂.1])
  · rintro rfl; simp [hp.1.ne',(sub_pos.mpr hp.2).ne']

private lemma chain (l : Haz) (ok : valid l) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ((censorMass p q l).map (fun z => z.1*log (z.1/z.2))).sum = p*log (p/q)+p*budget l := by
  induction l generalizing p q with
  | nil => simp [censorMass,budget]
  | cons z l ih =>
    obtain ⟨ha,hb⟩ := ok z (by simp)
    have sub : valid l := fun e he => ok e (List.mem_cons_of_mem _ he)
    have scale (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        log ((p*x)/(q*y))=log (p/q)+log (x/y) := by
      rw [show (p*x)/(q*y) = (p/q)*(x/y) by ring,log_mul (div_pos hp hq).ne' (div_pos hx hy).ne']
    simp only [censorMass,List.map_cons,List.sum_cons,budget,increment]
    rw [ih sub _ _ (mul_pos hp (sub_pos.mpr ha.2)) (mul_pos hq (sub_pos.mpr hb.2)),
      scale _ _ ha.1 hb.1,scale _ _ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]; ring

/-- **KL information lost by stopping a first-event clock early.**
Two models assign different conditional event probabilities at each inspection. The observed
outcomes are the first event time and one final no-event symbol. Cutting the horizon leaves
an exact KL deficit: the first model's survival probability up to the cut times the sum of
the remaining binary divergences weighted by their conditional survival probabilities.
For hazards strictly between zero and one, the cut loses no information exactly when the
two models agree at every removed inspection. The empty prefix and empty suffix are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.5, pp. 31–33 (chain rule for divergence).
Proved here: the censored first-event information deficit and its strictness criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem censored_hazard_divergence (u v : List (ℝ × ℝ))
    (ok : ∀ z ∈ u ++ v, z.1 ∈ Set.Ioo 0 1 ∧ z.2 ∈ Set.Ioo 0 1) :
    let K := fun l : List (ℝ × ℝ) =>
      let step := fun (z : ℝ × ℝ) (F : ℝ → ℝ → ℝ) p q =>
          p*z.1*log ((p*z.1)/(q*z.2)) + F (p*(1-z.1)) (q*(1-z.2))
      l.foldr step (fun p q => p*log (p/q)) 1 1
    let B := v.foldr (fun z d => (z.1*log (z.1/z.2)+(1-z.1)*log ((1-z.1)/(1-z.2)))+(1-z.1)*d) 0
    K (u ++ v)-K u = ((u.map fun z => 1-z.1).prod)*B ∧
      K u ≤ K (u ++ v) ∧ (K u=K (u ++ v) ↔ ∀ z ∈ v, z.1=z.2) := by
  intro K B
  have hK (l : Haz) (h : valid l) : K l=budget l := by
    have same (w : Haz) (p q : ℝ) : ((censorMass p q w).map (fun z => z.1*log (z.1/z.2))).sum =
        w.foldr (fun z (F : ℝ → ℝ → ℝ) x y => x*z.1*log ((x*z.1)/(y*z.2)) +
          F (x*(1-z.1)) (y*(1-z.2))) (fun x y => x*log (x/y)) p q := by
      induction w generalizing p q with
      | nil => simp [censorMass]
      | cons z w ih => simp [censorMass,ih]
    have a := chain l h 1 1 one_pos one_pos; rw [same] at a; simpa [K] using a
  have append (s : Haz) : budget (s++v)=budget s+((s.map fun z => 1-z.1).prod)*budget v := by
    induction s with
    | nil => simp [budget]
    | cons z s ih => simp only [List.cons_append,budget,List.map_cons,List.prod_cons,ih]; ring
  have hb (s : Haz) (h : valid s) : 0 ≤ budget s ∧ (budget s=0 ↔ ∀ z ∈ s, z.1=z.2) := by
    induction s with
    | nil => simp [budget]
    | cons z s ih =>
      obtain ⟨a,b⟩ := h z (by simp)
      have sub := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      have atom := increment_pos a b; have pos := sub_pos.mpr a.2
      simp only [budget,List.forall_mem_cons]
      refine ⟨add_nonneg atom.1 (mul_nonneg pos.le sub.1),?_⟩
      rw [add_eq_zero_iff_of_nonneg atom.1 (mul_nonneg pos.le sub.1),atom.2,
        mul_eq_zero,or_iff_right pos.ne',sub.2]
  have hv : valid v := fun z hz => ok z (List.mem_append_right _ hz)
  have hu : valid u := fun z hz => ok z (List.mem_append_left _ hz)
  have s : 0 < (u.map fun z => 1-z.1).prod := List.prod_pos fun _ he => by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he; exact sub_pos.mpr (hu z hz).1.2
  have fold (l : Haz) : l.foldr (fun z d => increment z.1 z.2+(1-z.1)*d) 0=budget l := by
    induction l with
    | nil => rfl
    | cons z l ih => simp only [List.foldr_cons,budget,ih]
  have hB : B=budget v := fold v
  rw [hK _ ok,hK _ hu,append,hB]; have nn := mul_nonneg s.le (hb v hv).1
  refine ⟨by ring,by linarith,?_⟩
  rw [eq_comm,add_eq_left,mul_eq_zero,or_iff_right s.ne',(hb v hv).2]

end InformationTheory
