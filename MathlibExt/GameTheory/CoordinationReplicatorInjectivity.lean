/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.CoordinationReplicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a profile from its replicator update

The updated strategies are the two marginals of a table proportional to `xᵢ Bᵢⱼ yⱼ`.
For two possible inputs, absorb the normalization into the first factor. Test the
difference of the tables against a row function minus a column function. The sum vanishes
by the marginal identities, but the test below makes each summand strictly positive
where the products differ. This also works on the boundary: there are no logarithms
of weights and no choice of a common support.
-/

open Finset Convexity
open scoped Matrix

namespace MathlibExt.GameTheory.CoordinationReplicator

variable {M N : Type*} [Fintype M] [Fintype N]

-- The sign of this difference of fractions detects the sign of `a * b - c * d`.
private theorem strict_test {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hne : a * b ≠ c * d) :
    0 < (a * b - c * d) * (a / (a + c) - d / (b + d)) := by
  have h₁ : 0 < a + c := by
    by_contra! h
    exact hne (by rw [show a = 0 by linarith, show c = 0 by linarith, zero_mul, zero_mul])
  have h₂ : 0 < b + d := by
    by_contra! h
    exact hne (by rw [show b = 0 by linarith, show d = 0 by linarith, mul_zero, mul_zero])
  rw [show a / (a + c) - d / (b + d) = (a * b - c * d) / ((a + c) * (b + d)) by
    field_simp
    ring, ← mul_div_assoc, ← sq]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (mul_pos h₁ h₂)

private theorem cancel_marginals (D : M → N → ℝ) (row : ∀ i, ∑ j, D i j = 0)
    (col : ∀ j, ∑ i, D i j = 0) (f : M → ℝ) (g : N → ℝ) :
    ∑ i, ∑ j, D i j * (f i - g j) = 0 := by
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_comm (f := fun i j => D i j * g j)]
  simp only [← sum_mul, row, col, zero_mul, sum_const_zero, sub_self]

private theorem recover_products (B : Matrix M N ℝ) (hB : ∀ i j, 0 < B i j)
    (x u : M → ℝ) (y v : N → ℝ) (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, 0 ≤ u i)
    (hy : ∀ j, 0 ≤ y j) (hv : ∀ j, 0 ≤ v j)
    (row : ∀ i, ∑ j, B i j * (x i * y j - u i * v j) = 0)
    (col : ∀ j, ∑ i, B i j * (x i * y j - u i * v j) = 0) :
    ∀ i j, x i * y j = u i * v j := by
  let D := fun i j => B i j * (x i * y j - u i * v j)
  let f := fun i => x i / (x i + u i)
  let g := fun j => v j / (y j + v j)
  have strict (i : M) (j : N) (hne : x i * y j ≠ u i * v j) :
      0 < D i j * (f i - g j) := by
    rw [show D i j = B i j * (x i * y j - u i * v j) from rfl, mul_assoc]
    exact mul_pos (hB i j) (strict_test (hx i) (hy j) (hu i) (hv j) hne)
  have nonneg (i : M) (j : N) : 0 ≤ D i j * (f i - g j) := by
    by_cases h : x i * y j = u i * v j
    · simp [D, h]
    · exact (strict i j h).le
  intro i j
  by_contra hne
  have hpos : 0 < ∑ k, ∑ l, D k l * (f k - g l) :=
    sum_pos' (fun k _ => sum_nonneg fun l _ => nonneg k l)
      ⟨i, mem_univ _, sum_pos' (fun l _ => nonneg i l) ⟨j, mem_univ _, strict i j hne⟩⟩
  exact hpos.ne' (cancel_marginals D row col f g)

omit [Fintype M] [Fintype N] in
private theorem recover_profile [Finite M] [Finite N] (z w : (M → ℝ) × (N → ℝ))
    (hz : z ∈ Set.range profileVec) (hw : w ∈ Set.range profileVec)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ i j, z.1 i / p * z.2 j = w.1 i / q * w.2 j) : z = w := by
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite N
  obtain ⟨_, h₁, _, h₂⟩ := mem_range_profileVec_iff.mp hz
  obtain ⟨_, h₃, _, h₄⟩ := mem_range_profileVec_iff.mp hw
  have hrow (i : M) : z.1 i / p = w.1 i / q := by
    simpa only [← mul_sum, h₂, h₄, mul_one] using sum_congr (s₁ := univ) rfl (fun j _ => h i j)
  have hpq : p = q := by
    have ht := sum_congr (s₁ := univ) rfl (fun i _ => hrow i)
    simpa only [← sum_div, h₁, h₃, one_div, inv_inj] using ht
  subst q
  refine Prod.ext (funext fun i => (div_left_inj₀ hp.ne').mp (hrow i)) (funext fun j => ?_)
  have hc := sum_congr (s₁ := univ) rfl (fun i _ => h i j)
  rw [← sum_mul, ← sum_mul, ← sum_div, ← sum_div, h₁, h₃] at hc
  exact mul_left_cancel₀ (one_div_ne_zero hq.ne') hc

/-- **One-step recovery.** For a strictly positive payoff matrix, the discrete replicator
map is injective on the product of the closed strategy simplices. In particular this
includes profiles with extinct alleles in the linkage-equilibrium interpretation. Derived
here from the marginal formulas for `replicatorMap`. -/
public theorem replicatorMap_injOn {B : Matrix M N ℝ} (hB : ∀ i j, 0 < B i j) :
    Set.InjOn (replicatorMap B) (Set.range profileVec) := by
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ heq
  have hp := payoff_profileVec_pos hB z
  have hq := payoff_profileVec_pos hB w
  apply recover_profile _ _ (Set.mem_range_self z) (Set.mem_range_self w) hp hq
  apply recover_products B hB _ _ _ _
    (fun i => div_nonneg (z.1.weights_nonneg i) hp.le)
    (fun i => div_nonneg (w.1.weights_nonneg i) hq.le)
    (fun j => z.2.weights_nonneg j) (fun j => w.2.weights_nonneg j)
  · intro i
    have h := congrFun (congrArg Prod.fst heq) i
    simp only [replicatorMap, Matrix.mulVec, dotProduct, mul_sum, sum_div,
      profileVec_fst, profileVec_snd] at h
    rw [← sub_eq_zero] at h
    rw [← sum_sub_distrib] at h
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h
    ring
  · intro j
    have h := congrFun (congrArg Prod.snd heq) j
    simp only [replicatorMap, Matrix.vecMul, dotProduct, mul_sum, sum_div,
      profileVec_fst, profileVec_snd] at h
    rw [← sub_eq_zero, ← sum_sub_distrib] at h
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    ring

end MathlibExt.GameTheory.CoordinationReplicator
