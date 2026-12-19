/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Guaranteed payments for assembling three complementary parcels -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FailedAssemblyPayments

/-- **Expected developer profit with payments to volunteers even after failed assembly.**
For each of three parcels the owner accepts a single offer at least as large as
its reservation cost, independently uniform on $[0,1]$. The project earns $V$ only
if all accept. An accepting owner receives its full offer on completion and the
fraction $1/(1+k^2)$ on failure. Each offer lies in $[0,1]$. Only the guaranteed
part is payable without the other acceptances; the remainder is contingent.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns resources
available together or apart. The three-owner purchase terms are specified here. -/
def profit (k V x y z : ℝ) := V * (x * y * z)-
  (x ^ 2 + y ^ 2 + z ^ 2 + k ^ 2 * (x * y * z) * (x + y + z)) / (1 + k ^ 2)

/-- **Guaranteeing even part of each accepted offer creates a nonzero entry hurdle.**
Fix $k>1$. A strictly profitable offer triple exists exactly at values above
$H=6k/(1+k^2)$. At $H$ the only offers without a loss are three zeros and three
copies of $1/k$. More generally if $V≥H$, any strictly positive triple breaking
even or better must have $(kt-1)^2≤(1+k^2)(V-H)t$ at each individual offer $t$.
Thus the first viable active offer is interior and all components of nearly viable
offers are constrained, not just the total price or the chance of completion.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares separate
and joint returns. The entry value and near-threshold bounds are derived here. -/
theorem hurdle (k : ℝ) (kbig : 1 < k) :
    let I := Set.Icc (0 : ℝ) 1; let D := 1 + k ^ 2; let H := 6 * k / D; let q := 1 / k
    (∀ V : ℝ, (∃ x ∈ I,∃ y ∈ I,∃ z ∈ I, 0<profit k V x y z) ↔ H<V) ∧
      (∀ x ∈ I,∀ y ∈ I,∀ z ∈ I, 0≤profit k H x y z ↔
        (x=0 ∧ y=0 ∧ z=0) ∨ (x=q ∧ y=q ∧ z=q)) ∧
      ∀ V≥H,∀ x ∈ Set.Ioc (0 : ℝ) 1,∀ y ∈ Set.Ioc (0 : ℝ) 1,∀ z ∈ Set.Ioc (0 : ℝ) 1,
        0≤profit k V x y z → ∀ t ∈ ({x, y, z} : Set ℝ), (k * t - 1) ^ 2≤D * (V - H) * t := by
  intro I D H q; have kp : 0<k := by linarith
  have dp : 0<D := by dsimp [D]; positivity
  have qp : 0<q := one_div_pos.mpr kp
  have qi : q ∈ I := ⟨qp.le, (div_le_iff₀ kp).2 (by linarith)⟩
  have root : k * q=1 := by dsimp [q]; field_simp
  have hd : H * D=6 * k := div_mul_cancel₀ _ dp.ne'
  let L := fun x y z : ℝ => ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2
  have id V x y z : D * (V - H) * (x * y * z) - D * profit k V x y z=
      L x y z + y * z * (k * x - 1) ^ 2 + x * z * (k * y - 1) ^ 2 + x * y * (k * z - 1) ^ 2 := by
    dsimp [profit, L, H, D]; field_simp [dp.ne']; ring
  have nn x y z : 0≤L x y z := by dsimp [L]; positivity
  have base x y z (nx : 0≤x) (ny : 0≤y) (nz : 0≤z) : D * profit k H x y z≤0 := by
    have h := id H x y z
    nlinarith only [h, nn x y z, mul_nonneg (mul_nonneg ny nz) (sq_nonneg (k * x - 1)),
      mul_nonneg (mul_nonneg nx nz) (sq_nonneg (k * y - 1)),
      mul_nonneg (mul_nonneg nx ny) (sq_nonneg (k * z - 1))]
  have shift V x y z : profit k V x y z - profit k H x y z=(V - H) * (x * y * z) := by
    dsimp [profit]; ring
  have even : profit k H q q q=0 := by
    have h := id H q q q; rw [root] at h; dsimp [L] at h
    exact (mul_eq_zero.mp (by nlinarith only [h] : D * profit k H q q q=0)).resolve_left dp.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro V; constructor
    · rintro ⟨x, hx, y, hy, z, hz, p⟩; by_contra no
      have lim := base x y z hx.1 hy.1 hz.1
      have old := nonpos_of_mul_nonpos_right lim dp
      have drop := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt no))
        (mul_nonneg (mul_nonneg hx.1 hy.1) hz.1)
      linarith only [p, old, drop, shift V x y z]
    · intro up; refine ⟨q, qi, q, qi, q, qi, ?_⟩; have d := shift V q q q; rw [even] at d
      linarith only [d, mul_pos (sub_pos.mpr up) (mul_pos (mul_pos qp qp) qp)]
  · intro x hx y hy z hz; constructor
    · intro good; have r := id H x y z
      have u := mul_nonneg (mul_nonneg hy.1 hz.1) (sq_nonneg (k * x - 1))
      have v := mul_nonneg (mul_nonneg hx.1 hz.1) (sq_nonneg (k * y - 1))
      have w := mul_nonneg (mul_nonneg hx.1 hy.1) (sq_nonneg (k * z - 1))
      have zero : L x y z≤0 := by nlinarith only [r, u, v, w, mul_nonneg dp.le good]
      dsimp [L] at zero
      have xy : x=y := by nlinarith only [zero, sq_nonneg (y - z), sq_nonneg (z - x)]
      have yz : y=z := by nlinarith only [zero, sq_nonneg (x - y), sq_nonneg (z - x)]
      subst y; subst z; by_cases xx : x=0
      · exact Or.inl ⟨xx, xx, xx⟩
      right; have h : k * x=1 := by
        by_contra bad
        have pos := mul_pos (sq_pos_of_ne_zero xx) (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))
        dsimp [L] at r; nlinarith only [r, pos, mul_nonneg dp.le good]
      have same := (mul_left_cancel₀ kp.ne' (h.trans root.symm)); exact ⟨same, same, same⟩
    · rintro (⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩)
      · simp [profit]
      · exact even.ge
  · intro V _ x hx y hy z hz good; have r := id V x y z
    have u := mul_nonneg (mul_pos hy.1 hz.1).le (sq_nonneg (k * x - 1))
    have v := mul_nonneg (mul_pos hx.1 hz.1).le (sq_nonneg (k * y - 1))
    have w := mul_nonneg (mul_pos hx.1 hy.1).le (sq_nonneg (k * z - 1))
    rintro t (h|h|h) <;> subst t
    · apply (mul_le_mul_iff_of_pos_left (mul_pos hy.1 hz.1)).mp
      nlinarith only [r, nn x y z, v, w, mul_nonneg dp.le good]
    · apply (mul_le_mul_iff_of_pos_left (mul_pos hx.1 hz.1)).mp
      nlinarith only [r, nn x y z, u, w, mul_nonneg dp.le good]
    · apply (mul_le_mul_iff_of_pos_left (mul_pos hx.1 hy.1)).mp
      nlinarith only [r, nn x y z, u, v, mul_nonneg dp.le good]

end MathlibExt.GameTheory.FailedAssemblyPayments
