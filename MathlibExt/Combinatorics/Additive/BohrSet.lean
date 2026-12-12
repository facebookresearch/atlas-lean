/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Bohr sets

The Bohr set of an abelian group with a finite set of frequencies, additive characters with
values in `ℝ / ℤ`, and a radius.

Sources: J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal.
9(5) (1999), 968–984, §2, https://doi.org/10.1007/s000390050105;
T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
§4.4, https://doi.org/10.1017/cbo9780511755149.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.BohrSet

/-- **Bohr set.** The Bohr set of an abelian group `G` with frequency set `Γ`, radius `ρ`
and rank `Γ.card`: the set of `x : G` with `‖γ x‖ ≤ ρ` for every `γ ∈ Γ`. The additive
characters take values in `UnitAddCircle = ℝ / ℤ`, whose norm is the distance to the
nearest integer. Membership uses the closed condition, and the frequency set may be empty.
The sources take `G` finite and `ρ > 0`.

Sources: J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal.
9(5) (1999), 968–984, §2, https://doi.org/10.1007/s000390050105;
T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
§4.4, https://doi.org/10.1017/cbo9780511755149. -/
def bohrSet {G : Type*} [AddCommGroup G] (Γ : Finset (G →+ UnitAddCircle)) (ρ : ℝ) :
    Set G :=
  {x | ∀ γ ∈ Γ, ‖γ x‖ ≤ ρ}

end MathlibExt.Combinatorics.BohrSet
