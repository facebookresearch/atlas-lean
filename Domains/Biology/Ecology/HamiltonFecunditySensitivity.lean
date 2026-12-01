/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Hamilton's fecundity sensitivity

Assume that the survival factor `p a` is positive and the fecundity `m a` is nonnegative at every
natural age `a` (survivorship uses `p 0`), and that at least one age in `1, …, N` has positive
fecundity. Given a root `r` of the Euler–Lotka equation and an age `a` in `1, …, N`, an additive
change `ε` in fecundity at `a` admits a local root branch through `r`. The derivative at `ε = 0` is
the discounted survivorship at `a` divided by the generation time at `r`. This is the finite-age
form of the fecundity indicator, with the positive generation time made explicit by the hypotheses.

The proof solves for the perturbation as a function of the growth rate, then uses the
one-dimensional inverse function theorem at the unperturbed root.

## References

* W. D. Hamilton, *The moulding of senescence by natural selection*, Journal of Theoretical
  Biology 12 (1966), 12–45, age-specific fecundity sensitivity.
  https://doi.org/10.1016/0022-5193(66)90184-6
* Annette Baudisch, *Hamilton's indicators of the force of selection*, Proceedings of the
  National Academy of Sciences 102 (2005), 8263–8268, Eq. (9).
  https://doi.org/10.1073/pnas.0502155102
-/

@[expose] public section

namespace Domains.Biology.Ecology.HamiltonFecunditySensitivity

open Finset Filter Topology Real

/-- **Survivorship** to age `x`: `l_x = ∏_{a < x} p_a`. -/
def survivorship (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∏ a ∈ range x, p a

/-- The **discrete Euler–Lotka sum** `∑_{x=1}^N e^{-rx} l_x m_x`. -/
noncomputable def lotkaSum (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ x ∈ Icc 1 N, exp (-(r * x)) * survivorship p x * m x

/-- The **generation time** `T = ∑_{x=1}^N x e^{-rx} l_x m_x`. -/
noncomputable def generationTime (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ x ∈ Icc 1 N, (x : ℝ) * exp (-(r * x)) * survivorship p x * m x

/-- **Constant survival factor.** If the survival factor is the same real number `p` at every
age, survivorship to natural age `x` is `p ^ x`. -/
theorem survivorship_const (p : ℝ) (x : ℕ) : survivorship (fun _ ↦ p) x = p ^ x := by
  simp [survivorship]

/-- **Fecundity at a single age.** If `a` is in `1, …, N` and fecundity vanishes at every
other age in that interval, the Euler–Lotka sum is its term at `a`, and generation time is
`a` times that sum. -/
theorem lotkaSum_generationTime_of_single_fecundity (N : ℕ) (p m : ℕ → ℝ) (r : ℝ)
    (a : ℕ) (ha : a ∈ Icc 1 N) (hm : ∀ x ∈ Icc 1 N, x ≠ a → m x = 0) :
    lotkaSum N p m r = exp (-(r * a)) * survivorship p a * m a ∧
      generationTime N p m r = (a : ℝ) * lotkaSum N p m r := by
  have hS : lotkaSum N p m r = exp (-(r * a)) * survivorship p a * m a := by
    unfold lotkaSum
    exact sum_eq_single_of_mem a ha (fun x hx hxa ↦ by rw [hm x hx hxa, mul_zero])
  refine ⟨hS, ?_⟩
  unfold generationTime
  rw [sum_eq_single_of_mem a ha (fun x hx hxa ↦ by rw [hm x hx hxa, mul_zero]), hS]
  simp only [mul_assoc]

private theorem lotkaSum_update (N : ℕ) (p m : ℕ → ℝ) (a : ℕ) (ha : a ∈ Icc 1 N)
    (ε s : ℝ) :
    lotkaSum N p (Function.update m a (m a + ε)) s =
      lotkaSum N p m s + ε * (exp (-(s * a)) * survivorship p a) := by
  rw [← sub_eq_iff_eq_add']
  simp only [lotkaSum, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem a ha]
  · rw [Function.update_self]
    ring
  · intro x _ hxa
    rw [Function.update_of_ne hxa, sub_self]

private theorem hasStrictDerivAt_discount (x : ℕ) (r : ℝ) :
    HasStrictDerivAt (fun s : ℝ ↦ exp (-(s * x))) (exp (-(r * x)) * -(x : ℝ)) r := by
  simpa only [one_mul, Pi.neg_apply, id_eq] using
    (((hasStrictDerivAt_id r).mul_const (x : ℝ)).neg).exp

private theorem hasStrictDerivAt_lotkaSum (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) :
    HasStrictDerivAt (lotkaSum N p m) (-generationTime N p m r) r := by
  unfold lotkaSum generationTime
  rw [← sum_neg_distrib]
  refine HasStrictDerivAt.fun_sum fun x _ ↦ ?_
  convert ((hasStrictDerivAt_discount x r).mul_const (survivorship p x)).mul_const (m x) using 1
  ring

/-- **Positive generation time.** If every survival factor is positive, every fecundity is
nonnegative, and some age in `1, …, N` has positive fecundity, then the generation time is
positive at any real growth rate `r`. -/
theorem generationTime_pos (N : ℕ) (p m : ℕ → ℝ) (hp : ∀ i, 0 < p i)
    (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ) :
    0 < generationTime N p m r := by
  have hweight (x : ℕ) (hx : x ∈ Icc 1 N) :
      0 < (x : ℝ) * exp (-(r * x)) * survivorship p x :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (mem_Icc.mp hx).1) (exp_pos _)) (prod_pos fun i _ ↦ hp i)
  obtain ⟨x, hx, hxm⟩ := hrep
  unfold generationTime
  exact sum_pos' (fun y hy ↦ mul_nonneg (hweight y hy).le (hm y))
    ⟨x, hx, mul_pos (hweight x hx) hxm⟩

/-- **Hamilton's fecundity sensitivity** (Hamilton 1966). With `p_a > 0` for all `a`, `m_x ≥ 0`
for all `x`, some `m_x > 0` with `1 ≤ x ≤ N`, and `r` solving the discrete Euler–Lotka equation
`lotkaSum N p m r = 1`, for an age `1 ≤ a ≤ N` the root `R(ε)` after changing `m_a` to `m_a + ε`
exists near `ε = 0`, equals `r` at `0`, and has derivative `e^{-ra} l_a / T` there.

Sources: Hamilton (1966); Baudisch (2005), eq. (9). -/
theorem hasDerivAt_root_fecundity (N : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ)
    (hr : lotkaSum N p m r = 1) (a : ℕ) (ha : a ∈ Icc 1 N) :
    ∃ R : ℝ → ℝ, R 0 = r ∧
      (∀ᶠ ε in 𝓝 0, lotkaSum N p (Function.update m a (m a + ε)) (R ε) = 1) ∧
      HasDerivAt R (exp (-(r * a)) * survivorship p a / generationTime N p m r) 0 := by
  let w (s : ℝ) := exp (-(s * a)) * survivorship p a
  have hw (s : ℝ) : 0 < w s := mul_pos (exp_pos _) (prod_pos fun i _ ↦ hp i)
  -- At each growth rate, `q` is the unique perturbation making the sum equal to one.
  let q (s : ℝ) := (1 - lotkaSum N p m s) / w s
  have hq0 : q r = 0 := by simp [q, hr]
  have hq : HasStrictDerivAt q (generationTime N p m r / w r) r := by
    have hw' := (hasStrictDerivAt_discount a r).mul_const (survivorship p a)
    convert ((hasStrictDerivAt_lotkaSum N p m r).const_sub 1).div hw' (hw r).ne' using 1
    rw [hr, sub_self, zero_mul, sub_zero, neg_neg, pow_two]
    exact (mul_div_mul_right _ _ (hw r).ne').symm
  have hq' : generationTime N p m r / w r ≠ 0 :=
    (div_pos (generationTime_pos N p m hp hm hrep r) (hw r)).ne'
  let R := hq.localInverse q _ r hq'
  refine ⟨R, ?_, ?_, ?_⟩
  · simpa only [R, hq0] using (hq.eventually_left_inverse hq').self_of_nhds
  · have hR : ∀ᶠ ε in 𝓝 0, q (R ε) = ε := by
      simpa only [R, hq0] using hq.eventually_right_inverse hq'
    filter_upwards [hR] with ε hε
    have he : 1 - lotkaSum N p m (R ε) = ε * w (R ε) := (div_eq_iff (hw (R ε)).ne').mp hε
    rw [lotkaSum_update N p m a ha]
    change lotkaSum N p m (R ε) + ε * w (R ε) = 1
    rw [add_comm, ← he, sub_add_cancel]
  · simpa only [R, hq0, inv_div, w] using (hq.to_localInverse hq').hasDerivAt

end Domains.Biology.Ecology.HamiltonFecunditySensitivity
