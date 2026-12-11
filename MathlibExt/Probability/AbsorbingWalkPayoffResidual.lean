/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Residual certificates for absorbed walk payoffs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk rows and hitting times, pp. 35–36. Vadhan defines graph-walk probabilities and
hitting times. Here the killed transition block, reward for exits and a supplied barrier give a
posteriori error bounds for a proposed payoff.
-/

@[expose] public section
namespace MathlibExt.Probability.AbsorbingWalkPayoffResidual
open Finset
variable {I : Type*} [Fintype I]

/-- **Payoff with a finite exit deadline.** The nonnegative transient table sends only
surviving mass to the next step. The immediate reward is the expected contribution from
exits on this step. At the deadline use the supplied terminal score on surviving states.
The probability reading requires row sums at most one; the recursion is also algebraic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk rows and hitting times, pp. 35–36. Vadhan models walk transitions and hitting
times. This killed-payoff recursion keeps a boundary reward and a horizon explicitly. -/
noncomputable def value (P : I → I → ℝ) (r g : I → ℝ) : ℕ → I → ℝ
  | 0,i => g i
  | n+1,i => r i+∑ j,P i j*value P r g n j

/-- **Residual identity and a shrinking barrier certificate.** Start with an approximate
payoff $u$. Its local defect is immediate reward plus the expected surviving continuation
minus $u$. The error at any finite deadline equals the payoff recursion on this defect
with terminal error $g-u$. If a nonnegative barrier $b$ bounds the initial absolute error
and its one-step decrease bounds the absolute defect, every finite horizon stays within
that barrier. More sharply, the bound consists of the accumulated local barrier decreases
and the propagated absolute terminal error, retaining any terminal slack.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk rows and hitting times, pp. 35–36. The textbook studies finite walks; this
two-sided residual certificate uses nonnegative transient weights and does not assume an
asymptotic hitting-time bound. -/
theorem audit (P : I → I → ℝ) (nn : ∀ i j, 0 ≤ P i j) (r g u b : I → ℝ) :
    let d := fun i ↦ r i+(∑ j,P i j*u j)-u i
    let loss := fun i ↦ b i-(∑ j,P i j*b j)
    (∀ n i,value P r g n i-u i=value P d (fun j ↦ g j-u j) n i) ∧
      ((∀ i,|g i-u i| ≤ b i) → (∀ i,|d i| ≤ loss i) → ∀ n i,
        |value P r g n i-u i| ≤ value P loss (fun j ↦ |g j-u j|) n i ∧
        value P loss (fun j ↦ |g j-u j|) n i=b i-value P (fun _ ↦ 0) (fun j ↦ b j-|g j-u j|) n i ∧
        value P loss (fun j ↦ |g j-u j|) n i ≤ b i) := by
  intro d loss
  have id (R G U : I → ℝ) (n : ℕ) (i : I) : value P R G n i-U i=
      value P (fun k ↦ R k+(∑ j,P k j*U j)-U k) (fun k ↦ G k-U k) n i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [value]; simp_rw [← ih,mul_sub,sum_sub_distrib]; ring
  refine ⟨id r g u,?_⟩
  intro terminal defect n i
  have major k a : |value P d (fun j ↦ g j-u j) k a| ≤ value P loss (fun j ↦ |g j-u j|) k a := by
    induction k generalizing a with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [value]; apply (abs_add_le ..).trans; apply add_le_add (defect a)
      apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro j _
      rw [abs_mul,abs_of_nonneg (nn a j)]; exact mul_le_mul_of_nonneg_left (ih j) (nn a j)
  let Z := value P (fun _ ↦ 0) (fun j ↦ b j-|g j-u j|)
  have positive k a : 0 ≤ Z k a := by
    induction k generalizing a with
    | zero => exact sub_nonneg.mpr (terminal a)
    | succ k ih => exact add_nonneg le_rfl (sum_nonneg fun j _ ↦ mul_nonneg (nn a j) (ih j))
  have telesc k a : value P loss (fun j ↦ |g j-u j|) k a=b a-Z k a := by
    induction k generalizing a with
    | zero => change |g a-u a| = b a-(b a-|g a-u a|); ring
    | succ k ih =>
      simp only [value,Z,zero_add]; simp_rw [ih,mul_sub,sum_sub_distrib]; dsimp [loss,Z]; ring
  exact ⟨(id r g u n i) ▸ major n i,telesc n i,(telesc n i).le.trans (sub_le_self _ (positive n i))⟩

end MathlibExt.Probability.AbsorbingWalkPayoffResidual
