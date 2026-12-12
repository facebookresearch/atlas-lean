/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TwoReactionDynamicACR

/-! # Analytic classification of two-reaction dynamic ACR

The algebraic and static results are proved in `Domains`. These statements
address convergence of maximal positive trajectories.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorems 3.6–3.7, 4.1–4.2, 5.1.
-/

@[expose] public section

namespace WantedExt.Biology.TwoReactionDynamicACRWanted

open Domains.Biology.Dynamics.TwoReactionACR

/-- Fixed-rate, fixed-value form of the rank-one dynamic ACR classification.
Both convergence on the kinetic compatibility basin and global weak
attraction have the same criterion, including the static value. Taking
some or all positive rate pairs yields the network-level equivalences.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 3.6. -/
theorem_wanted rank_one_dynamic {r s : Reaction} (h : RankOne r s)
    {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (i : Species) (a : ℝ) :
    (WeakSpaceAt r s k l i a ↔ StaticAt r s k l i a ∧ Inward r s) ∧
    (GloballyWeak r s k l i a ↔ StaticAt r s k l i a ∧ Inward r s) ∧
    (FullSpaceAt r s k l i a ↔ StaticAt r s k l i a ∧ Inward r s)

/-- For rank-one dynamic ACR, wide compatibility allows a nonpositive
product of vector components; full basin requires that this product vanish.
The kinetic line must meet the robustness hyperplane in the positive orthant.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 3.7 and Eq. (3.6). -/
theorem_wanted rank_one_basins {r s : Reaction} (h : RankOne r s)
    {k l : ℝ} (hk : 0 < k) (hl : 0 < l) {i : Species} {a : ℝ}
    (hd : FullSpaceAt r s k l i a) :
    (WideCompatibility r s k l i a ↔ (vector r).1 * (vector r).2 ≤ 0) ∧
    (FullBasinAt r s k l i a ↔ (vector r).1 * (vector r).2 = 0)

/-- For the unique positive tangent line, global weak attraction is
exactly the inward-arrow condition for both reactions.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorems 4.1(2), 5.1(b). -/
theorem_wanted globally_weak_iff_inward {r s : Reaction} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    {i : Species} {a : ℝ} (ha : TangentLine r s k l i a)
    (hu : ∀ b, TangentLine r s k l i b → b = a) :
    GloballyWeak r s k l i a ↔ Inward r s ∧ Inward s r

/-- For the unique, globally weakly attracting tangent line, arbitrary
nontrivial subspace convergence is equivalent to the nonnegative slope sum.
A cylinder and a full basin have the stronger stated criteria when both
components are active. Basin here means a set from which all the indicated
limits hold, not the exact set of every initial state with that limit.

Derived here using the sign of the summary theorem and the corrected
transverse drift in Eq. (4.3): with increasing source exponent and
positive first normal direction the drift has sign `σ₁−σ₂`.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorems 4.2, 5.1(c–e). -/
theorem_wanted invariant_line_basins {r s : Reaction} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    {i : Species} {a : ℝ} (ha : TangentLine r s k l i a)
    (hu : ∀ b, TangentLine r s k l i b → b = a) (hw : GloballyWeak r s k l i a) :
    (SubspaceAt r s k l i a ↔ 0 ≤ slopeTerm i r s + slopeTerm i s r) ∧
    (BothActive r s k l →
      (CylinderAt r s k l i a ↔ 0 < slopeTerm i r s + slopeTerm i s r) ∧
      (FullBasinAt r s k l i a ↔ 0 ≤ slopeTerm i r s ∧ 0 ≤ slopeTerm i s r))

end WantedExt.Biology.TwoReactionDynamicACRWanted
