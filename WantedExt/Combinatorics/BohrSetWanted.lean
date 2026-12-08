/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

namespace MathlibExt.Combinatorics.BohrSetWanted

/-- The Bohr set in a finite abelian group with frequency set `Γ`, positive radius
`ρ`, and rank `Γ.card`, bundled with its exact membership characterization.
The additive characters take values in `UnitAddCircle = ℝ / ℤ`; its norm is the
distance to the nearest integer and lies in `[0, 1 / 2]`. Membership uses the closed
condition `‖γ x‖ ≤ ρ` for every frequency, and the frequency set may be empty.

Sources: J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal.
9(5) (1999), 968–984, §2, https://doi.org/10.1007/s000390050105;
T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
§4.4, https://doi.org/10.1017/cbo9780511755149. -/
public def_wanted bohrSet {G : Type*} [AddCommGroup G] [Finite G]
    (Γ : Finset (G →+ UnitAddCircle)) (ρ : ℝ) (hρ : 0 < ρ) :
    {B : Set G // ∀ x : G, x ∈ B ↔ ∀ γ ∈ Γ, ‖γ x‖ ≤ ρ}

end MathlibExt.Combinatorics.BohrSetWanted
