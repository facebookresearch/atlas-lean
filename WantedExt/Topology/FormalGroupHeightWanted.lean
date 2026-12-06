/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.RingTheory.PowerSeries.Order
public import MathlibExt.RingTheory.FormalGroup.CoordinateChange

@[expose] public section

namespace MathlibExt.Topology.FormalGroupHeightWanted

/-- The formal sum `[n]_F(T)` of `n` copies of the variable under the law `F`. -/
noncomputable def nSeries {k : Type*} [CommRing k] (F : FormalGroup k) (n : ℕ) :
    PowerSeries k :=
  ((FormalGroup.instAddMonoidPoint (σ := Unit) F).nsmul n
    ⟨PowerSeries.X, PowerSeries.HasSubst.X ()⟩).val

/-- Height is infinite for the zero `p`-series; finite height `n ≥ 1` means that
its least nonzero exponent is `p ^ n`. -/
def HasHeight {k : Type*} [CommRing k] (F : FormalGroup k) (p : ℕ) (h : ℕ∞) : Prop :=
  (h = ⊤ ∧ nSeries F p = 0) ∨
    ∃ n : ℕ, 1 ≤ n ∧ h = (n : ℕ∞) ∧
      PowerSeries.order (nSeries F p) = ((p ^ n : ℕ) : ℕ∞)

/-- A one-dimensional commutative formal group law over a field of positive
characteristic `p` has a unique height. If its `p`-series is nonzero, its first
nonzero term has degree `p ^ h` for a positive integer `h`; the zero series has
infinite height. A formal change of coordinate preserves the first exponent
and hence the height. Here `nSeries F p` is the formal sum of `p` copies of `T`,
and `PowerSeries.order` is its least nonzero exponent, or infinity for zero.

Sources: N. P. Strickland, *Formal Schemes and Formal Groups*, §7.1, “Heights”,
https://arxiv.org/abs/math/0011121; D. C. Ravenel, *Complex Cobordism and Stable
Homotopy Groups of Spheres*, Appendix 2, §§2–3,
https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf. -/
public theorem_wanted existsUnique_height
    (k : Type*) [Field k] (p : ℕ) (hp : 0 < p) [CharP k p]
    (F : FormalGroup k) [F.IsComm] :
    (∃! h : ℕ∞, HasHeight F p h) ∧
      ∀ (G : FormalGroup k) [G.IsComm] (_ : FormalGroup.LawIso F G),
        PowerSeries.order (nSeries F p) = PowerSeries.order (nSeries G p) ∧
          ∀ h : ℕ∞, HasHeight F p h ↔ HasHeight G p h

end MathlibExt.Topology.FormalGroupHeightWanted
