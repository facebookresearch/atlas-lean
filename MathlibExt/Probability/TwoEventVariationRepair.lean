/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Variation repair under two overlapping marginal constraints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan gives the half-norm rule for variation. The
two-event repair interval and its exact excess cost are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.TwoEventVariationRepair

/-- **Twice the variation distance at a proposed intersection mass.** For target
margins $a,b$ the four candidate masses in order are intersection, first only, second only,
and neither. The argument $t$ is their intersection; feasible values lie between the usual
lower and upper Fréchet bounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan expresses statistical difference by a half-norm.
This four-cell marginal-repair objective is defined here. -/
noncomputable def loss (u v w z a b t : ℝ) := |t-u|+|a-t-v|+|b-t-w|+|1-a-b+t-z|

private theorem pair (a b x : ℝ) (le : a ≤ b) :
    |x-a|+|x-b|=b-a+2*(max (a-x) 0+max (x-b) 0) := by
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> linarith

/-- **Clamp the two middle residual locations to obtain every optimal repair.**
The old table has four cells and the proposed marginal probabilities lie in $[0,1]$.
Order the four residual locations stated below from $l$ through $u$. All minimizing
intersections lie between the clamped middle two, endpoints included. The excess over the
minimum is twice the distance to that interval plus twice the distance to the clamped
outer interval for the displayed half-norm numerator. The first endpoint attains the bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan defines variation on finite distributions. The
complete interval of closest tables under two marginal constraints is proved here. -/
theorem repair (p q r s a b l m n u : ℝ) (pa : a ∈ Set.Icc (0 : ℝ) 1)
    (pb : b ∈ Set.Icc (0 : ℝ) 1) (lm : l ≤ m) (mn : m ≤ n) (nu : n ≤ u)
    (perm : [p, a - q, b - r, s - 1 + a + b].Perm [l, m, n, u]) :
    let A := max 0 (a+b-1); let B := min a b
    let c := fun z ↦ max A (min B z); let d := fun x y t ↦ max (x-t) 0+max (t-y) 0
    (∀ t,t∈Set.Icc A B ↔ 0 ≤ t ∧ 0 ≤ a-t ∧ 0 ≤ b-t ∧ 0 ≤ 1-a-b+t) ∧
      c m∈Set.Icc A B ∧ ∀ t,t∈Set.Icc A B →
        loss p q r s a b t-loss p q r s a b (c m)=2*(d (c m) (c n) t+d (c l) (c u) t) ∧
          (loss p q r s a b t=loss p q r s a b (c m) ↔ t∈Set.Icc (c m) (c n)) := by
  intro A B c d
  have AB : A ≤ B := by
    dsimp [A,B]; exact max_le (le_min pa.1 pb.1) (le_min (by linarith [pb.2]) (by linarith [pa.2]))
  have valid z : c z∈Set.Icc A B := ⟨le_max_left ..,max_le AB (min_le_left ..)⟩
  have mono : Monotone c := fun _ _ le ↦ max_le_max_left _ (min_le_min_left _ le)
  have clip t z (ok : t∈Set.Icc A B) : |t-z|=|z-c z|+|t-c z| := by
    obtain ⟨L,H⟩ := ok; dsimp [c]; rcases le_total z A with low|low
    · rw [min_eq_right (low.trans AB),max_eq_left low,abs_of_nonneg (sub_nonneg.mpr (low.trans L)),
          abs_of_nonpos (sub_nonpos.mpr low),abs_of_nonneg (sub_nonneg.mpr L)]; ring
    · rcases le_total z B with hi|hi
      · simp [min_eq_right hi,max_eq_right low]
      · rw [min_eq_left hi,max_eq_right AB,abs_of_nonpos (sub_nonpos.mpr (H.trans hi)),
            abs_of_nonneg (sub_nonneg.mpr hi),abs_of_nonpos (sub_nonpos.mpr H)]; ring
  have score t (ok : t∈Set.Icc A B) : loss p q r s a b t=
      |l-c l|+|m-c m|+|n-c n|+|u-c u|+(c u-c l)+(c n-c m)+2*(d (c l) (c u) t+d (c m) (c n) t) := by
    have eq := (perm.map (fun x ↦ |t-x|)).sum_eq
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at eq
    have h1 : |a-t-q|=|t-(a-q)| := by rw [← abs_neg]; congr 1; ring
    have h2 : |b-t-r|=|t-(b-r)| := by rw [← abs_neg]; congr 1; ring
    have h3 : 1-a-b+t-s=t-(s-1+a+b) := by ring
    dsimp only [loss]; rw [h1,h2,h3]
    rw [show |t-p|+|t-(a-q)|+|t-(b-r)|+|t-(s-1+a+b)|=|t-l|+(|t-m|+(|t-n|+|t-u|)) by
      linarith only [eq]]
    rw [clip t l ok,clip t m ok,clip t n ok,clip t u ok]; dsimp only [d]
    linarith only [pair (c l) (c u) t (mono (lm.trans (mn.trans nu))),pair (c m) (c n) t (mono mn)]
  refine ⟨?_,valid m,?_⟩
  · intro t; simp only [A,B,Set.mem_Icc,max_le_iff,le_min_iff]; grind only
  · intro t ok
    have dz (x y t : ℝ) : d x y t=0 ↔ x ≤ t ∧ t ≤ y := by
      dsimp [d]; simp only [max_def]; split_ifs <;> grind only
    have nn (x y t : ℝ) : 0 ≤ d x y t := add_nonneg (le_max_right ..) (le_max_right ..)
    have inner := (dz _ _ _).mpr (And.intro (le_refl (c m)) (mono mn))
    have outer := (dz _ _ _).mpr (And.intro (mono lm) (mono (mn.trans nu)))
    have diff := score t ok; have ref := score (c m) (valid m); rw [inner,outer] at ref
    have cost : loss p q r s a b t-loss p q r s a b (c m)=
        2*(d (c m) (c n) t+d (c l) (c u) t) := by
      linarith only [diff,ref]
    refine ⟨cost,⟨?_,?_⟩⟩
    · intro e; apply (dz _ _ _).mp
      linarith only [e,cost,nn (c m) (c n) t,nn (c l) (c u) t]
    · rintro ⟨left,right⟩
      have a := (dz _ _ _).mpr ⟨left,right⟩
      have b := (dz _ _ _).mpr ⟨(mono lm).trans left,right.trans (mono nu)⟩
      linarith only [a,b,cost]

end MathlibExt.Probability.TwoEventVariationRepair
