/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Repairing incompatible finite measurements of a Lipschitz oracle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, real-valued oracle sampling, pp. 24–25. Vadhan samples numerical values of an oracle. The
Lipschitz promise, discard budget, conflict graph and sharp repair tradeoff are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.LipschitzReportRepairFrontier
open Finset
variable {I X : Type*} [PseudoMetricSpace X]

/-- **Half the largest pair excess in a retained report.** Take the largest
difference of reported values minus their site distance over ordered pairs and divide by two.
The empty report has radius zero; in a nonempty report diagonal pairs contribute zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, real-valued oracle sampling, pp. 24–25. Vadhan considers sampling a numerical oracle. The
pair-excess radius for noisy Lipschitz measurements is defined here. -/
noncomputable def radius (x : I → X) (y : I → ℝ) (S : Finset I) :=
  if h : S.Nonempty then (S.sup' h (fun i ↦ S.sup' h (fun j ↦ y i-y j-dist (x i) (x j))))/2 else 0

private theorem fits (x : I → X) (y : I → ℝ) (S : Finset I) (t : ℝ) :
    (∃ f : X → ℝ,(∀ a b,|f a-f b|≤dist a b) ∧ ∀ i ∈ S,|f (x i)-y i|≤t) ↔
      ∀ i ∈ S,∀ j ∈ S,y i-y j≤dist (x i) (x j)+2*t := by
  classical
  constructor
  · rintro ⟨f,lip,close⟩ i hi j hj
    have a := (abs_le.mp (close i hi)).1; have b := (abs_le.mp (close j hj)).2
    have c := (abs_le.mp (lip (x i) (x j))).2; linarith
  · intro pairs; by_cases h : S.Nonempty
    · let cone := fun z i ↦ y i+t+dist z (x i); let f := fun z ↦ S.inf' h (cone z)
      have one a b : f a-f b≤dist a b := by
        obtain ⟨j,hj,eq⟩ := exists_mem_eq_inf' h (cone b)
        have le := inf'_le (cone a) hj; change f b=cone b j at eq; change f a≤cone a j at le
        rw [eq]; dsimp [cone] at le ⊢; linarith only [le,dist_triangle a b (x j)]
      refine ⟨f,fun a b ↦ abs_le.mpr ⟨?_,one a b⟩,?_⟩
      · have g := one b a; rw [dist_comm b a] at g; linarith
      · intro i hi; apply abs_le.mpr; constructor
        · have low : y i-t≤f (x i) := le_inf' h _ (fun j hj ↦ by
            dsimp [cone]; linarith only [pairs i hi j hj])
          linarith only [low]
        · have le := inf'_le (cone (x i)) hi; change f (x i)≤cone (x i) i at le
          dsimp [cone] at le; rw [dist_self,add_zero] at le; linarith
    · refine ⟨fun _ ↦ 0,by simp [dist_nonneg],?_⟩; intro i hi; exact (h ⟨i,hi⟩).elim

/-- **Exact tolerance and discard-price tradeoff.** Given finitely many reports at
sites of a pseudometric space, prices for discarded reports, and a nonnegative
price budget, a nonnegative tolerance permits a unit Lipschitz explanation exactly when the
discarded sites can cover every conflicting pair within budget. A pair conflicts when its
reported difference exceeds its site distance plus twice the tolerance. The smallest feasible
tolerance is attained by retaining a budget-feasible set with minimum pair-excess radius;
the explaining function is defined on the whole space. Sites need not be distinct.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, real-valued oracle sampling, pp. 24–25. Vadhan studies queries to an oracle with
numerical outputs. The repair budget, pair obstruction and exact optimum here concern a Lipschitz
promise. -/
theorem frontier [DecidableEq I] (x : I → X) (y c : I → ℝ) (S : Finset I)
    (budget : ℝ) (nonneg : 0 ≤ budget) :
    let affordable := fun R : Finset I ↦ R⊆S ∧ (∑ i ∈ S \ R,c i)≤budget
    let feasible := fun t : ℝ ↦ 0≤t ∧ ∃ R,affordable R ∧
      ∃ f : X → ℝ,(∀ a b,|f a-f b|≤dist a b) ∧ ∀ i ∈ R,|f (x i)-y i|≤t
    (∀ t,feasible t ↔ 0≤t ∧ ∃ R,affordable R ∧ ∀ i ∈ S,∀ j ∈ S,
      dist (x i) (x j)+2*t < y i-y j → i∉R ∨ j∉R) ∧
      ∃ R,affordable R ∧ IsLeast {t | feasible t} (radius x y R) ∧
        ∀ T,affordable T → radius x y R≤radius x y T := by
  classical
  intro affordable feasible
  have rad R (t : ℝ) (nt : 0≤t) : radius x y R≤t ↔
      ∀ i ∈ R,∀ j ∈ R,y i-y j≤dist (x i) (x j)+2*t := by
    by_cases h : R.Nonempty
    · rw [radius,dite_eq_left h,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]; constructor
      · intro bound i hi j hj
        have l := (le_sup' (fun j ↦ y i-y j-dist (x i) (x j)) hj).trans
          (le_sup' (fun i ↦ R.sup' h (fun j ↦ y i-y j-dist (x i) (x j))) hi)
        linarith only [l,bound]
      · intro pair; apply sup'_le; intro i hi; apply sup'_le; intro j hj
        linarith only [pair i hi j hj]
    · rw [not_nonempty_iff_eq_empty.mp h]; simp [radius,nt]
  have pos R : 0≤radius x y R := by
    by_cases h : R.Nonempty
    · obtain ⟨i,hi⟩ := h; rw [radius,dite_eq_left (show R.Nonempty from ⟨i,hi⟩)]
      apply div_nonneg _ (by norm_num)
      have l := (le_sup' (fun j ↦ y i-y j-dist (x i) (x j)) hi).trans
        (le_sup' (fun i ↦ R.sup' ⟨_,hi⟩ (fun j ↦ y i-y j-dist (x i) (x j))) hi)
      simpa only [dist_self,sub_self,sub_zero] using l
    · simp [radius,h]
  constructor
  · intro t; constructor
    · rintro ⟨nt,R,ok,f,lip,near⟩; refine ⟨nt,R,ok,?_⟩; intro i _ j _ bad
      by_contra! both; exact bad.not_ge ((fits x y R t).mp ⟨f,lip,near⟩ i both.1 j both.2)
    · rintro ⟨nt,R,ok,hit⟩; refine ⟨nt,R,ok,(fits x y R t).mpr ?_⟩
      intro i hi j hj; by_contra! bad; exact (hit i (ok.1 hi) j (ok.1 hj) bad).elim (· hi) (· hj)
  · let choices := S.powerset.filter affordable
    have mem T : T∈choices ↔ affordable T := by
      simp only [choices,mem_filter,mem_powerset]; exact ⟨And.right,fun a ↦ ⟨a.1,a⟩⟩
    have ss : affordable S := ⟨Subset.rfl,by simpa using nonneg⟩
    obtain ⟨R,ok,minimal⟩ := exists_min_image choices (radius x y) ⟨S,(mem S).mpr ss⟩
    refine ⟨R,(mem R).mp ok,⟨⟨pos R,R,(mem R).mp ok,
      (fits _ _ _ _).mpr ((rad R _ (pos R)).mp le_rfl)⟩,?_⟩,
      fun T ot ↦ minimal T ((mem T).mpr ot)⟩
    rintro t ⟨nt,T,ot,valid⟩
    exact (minimal T ((mem T).mpr ot)).trans ((rad T t nt).mpr ((fits _ _ _ _).mp valid))

end MathlibExt.Probability.LipschitzReportRepairFrontier
