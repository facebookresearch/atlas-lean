/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **Likelihood envelope for an unknown geometric waiting probability.**
For $n$ failures before the first success, the largest mass over $p\in[l,1]$ occurs at
$\max(l,1/(n+1))$. With $l>0$, the envelope normalizer is a finite prefix plus one explicit
tail probability. If arbitrarily small positive success probabilities are allowed, no
summable reference mass has a finite common likelihood ratio: even a conservative choice
of $p$ at each length forces a harmonic lower bound.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.4, p. 175 (geometric model), and §13.5, p. 253
(universal probability assignment).
Proved here: the clipped likelihood maximum, exact tail normalizer and unrestricted obstruction.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem geometric_envelope_cutoff (l : ℝ) (hl : l ∈ Set.Ioc 0 1) :
    let f := fun (p : ℝ) (n : ℕ) => p*(1-p)^n
    let c := fun n : ℕ => 1/((n:ℝ)+1)
    let G := fun n => f (max l (c n)) n
    (∀ n,IsGreatest {z | ∃ p ∈ Set.Icc l 1, f p n=z} (G n)) ∧
      (∀ N,c N≤l → HasSum G ((∑ j ∈ range N,G j)+(1-l)^N)) ∧
      ¬ ∃ (Q : ℕ → ℝ) (D : ℝ),Summable Q ∧ ∀ n,∀ p∈Set.Ioc (0:ℝ) 1,f p n≤D*Q n := by
  intro f c G
  have cp n : 0<c n := by dsimp only [c]; positivity
  have le1 n : c n≤1 := by
    dsimp only [c]; rw [div_le_one (by positivity)]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have dec {i j : ℕ} (ij : i≤j) : c j≤c i := by
    dsimp only [c]; apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right ij 1
  have peak (n : ℕ) : IsGreatest {z | ∃ p ∈ Set.Icc l 1,f p n=z} (G n) := by
    let v := max l (c n); have low := le_max_left l (c n); have hi := max_le hl.2 (le1 n)
    refine ⟨⟨v,⟨low,hi⟩,rfl⟩,?_⟩; rintro _ ⟨p,hp,rfl⟩; change f p n≤f v n
    cases n with
    | zero => dsimp [f,v,c]; simpa [max_eq_right hl.2] using hp.2
    | succ n =>
      let m := n+1
      have der x : HasDerivAt (fun y => f y m) ((1-x)^n*(1-((m:ℝ)+1)*x)) x := by
        have h := (hasDerivAt_id x).mul (((hasDerivAt_id x).const_sub 1).pow m)
        convert h using 1 <;> first | rfl | dsimp [m]; push_cast; simp [pow_succ]; ring
      have up : MonotoneOn (fun y => f y m) (Set.Icc 0 (c m)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by dsimp [f]; fun_prop)
          (fun x _ => (der x).differentiableAt.differentiableWithinAt)
        intro x hx; rw [(der x).deriv]; rw [interior_Icc] at hx
        apply mul_nonneg (pow_nonneg (sub_nonneg.mpr (hx.2.le.trans (le1 _))) _)
        have b := (le_div_iff₀ (by positivity : 0<(m:ℝ)+1)).mp hx.2.le; linarith only [b]
      have down : AntitoneOn (fun y => f y m) (Set.Icc (c m) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by dsimp [f]; fun_prop)
          (fun x _ => (der x).differentiableAt.differentiableWithinAt)
        intro x hx; rw [(der x).deriv,interior_Icc] at *
        apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.mpr hx.2.le) _)
        have b := (div_le_iff₀ (by positivity : 0<(m:ℝ)+1)).mp hx.1.le; linarith only [b]
      by_cases h : p≤c m
      · have e : v=c m := max_eq_right (hp.1.trans h); rw [e]
        exact up ⟨hl.1.le.trans hp.1,h⟩ ⟨(cp _).le,le_rfl⟩ h
      · have le := le_of_not_ge h
        exact down ⟨le_max_right _ _,hi⟩ ⟨le,hp.2⟩ (max_le hp.1 le)
  refine ⟨peak,?_,?_⟩
  · intro N cut
    have gs := hasSum_geometric_of_lt_one (sub_nonneg.mpr hl.2) (by linarith only [hl.1])
    have g := gs.mul_left (l*(1-l)^N)
    have tail : HasSum (fun j => G (j+N)) ((1-l)^N) := by
      convert g using 1
      · funext j; dsimp only [G,f]
        rw [max_eq_left ((dec (Nat.le_add_left N j)).trans cut),pow_add]; ring
      · field_simp [hl.1.ne']; ring
    apply (hasSum_nat_add_iff' N).mp; simpa only [add_sub_cancel_left] using tail
  · rintro ⟨Q,D,summ,bd⟩
    have low (n : ℕ) : 1/((n:ℝ)+1)≤(4*D)*Q n := by
      let p := 1/(2*((n:ℝ)+1)); have pp : 0<p := by dsimp [p]; positivity
      have pn : p≤1 := by
        dsimp only [p]; rw [div_le_one (by positivity)]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
      have bern := one_add_mul_sub_le_pow (by linarith only [pn] : -1≤1-p) n
      have h : 1/2≤(1-p)^n := by
        have u : ((n:ℝ)+1)*p=1/2 := by dsimp only [p]; field_simp
        linarith only [bern,u,pp]
      have b := bd n p ⟨pp,pn⟩; change p*(1-p)^n≤_ at b
      have v : 1/((n:ℝ)+1)=2*p := by dsimp only [p]; field_simp
      rw [v]; linarith only [b,mul_le_mul_of_nonneg_left h pp.le]
    have nn (n : ℕ) : 0≤1/((n:ℝ)+1) := by positivity
    have sm := Summable.of_nonneg_of_le nn low (summ.mul_left (4*D))
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using sm))

end InformationTheory
