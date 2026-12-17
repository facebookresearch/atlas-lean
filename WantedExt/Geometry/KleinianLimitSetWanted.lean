/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Hyperbolic.KleinianGroup

/-! # The upper half-space action and independence of the limit-set basepoint -/

open scoped MatrixGroups

namespace MathlibExt.Hyperbolic.KleinianGroup

/-- **Möbius action on upper half-space.** The action of $\mathrm{PSL}_2(\mathbb C)$ on
hyperbolic three-space sends each point to its image under the Poincaré extension formula for
any determinant-one representative.

Source: [M. Kapovich, *Kleinian Groups in Higher Dimensions* (§2, p. 487)][kapovich2007kleinian]. -/
public def_wanted upperHalfSpaceMobiusAction :
    {act : MulAction PSL(2, ℂ) UpperHalfSpace3 //
      ∀ (A : SL(2, ℂ)) (x : UpperHalfSpace3),
        @SMul.smul _ _ act.toSMul (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) A) x =
          upperHalfSpaceImage A x}

/-- **Basepoint independence of the limit set.** For a Kleinian group, the set of ideal
boundary points in the orbit closure is the same for every point of hyperbolic three-space.

Source: [M. Kapovich, *Kleinian Groups in Higher Dimensions* (§2, p. 488)][kapovich2007kleinian]. -/
public theorem_wanted limitSetAt_eq_limitSet (Γ : KleinianGroup) (x : UpperHalfSpace3) :
    Γ.limitSetAt x = Γ.limitSet

end MathlibExt.Hyperbolic.KleinianGroup
