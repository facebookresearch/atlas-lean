/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RepresentationTheory.Semisimple

universe u v w

namespace Representation

/-- **Semisimplification with the same characteristic polynomials.** Every representation `ρ`
of a group `Φ` on a finite-dimensional vector space `V` over a field `k` admits a semisimple
representation `φ` on a finite-dimensional `k`-vector space `W` with the same dimension and
`det(T - φ(s)) = det(T - ρ(s))` for every `s : Φ`.

Semisimplicity means that every subrepresentation has a complement. `LinearMap.charpoly`
uses the convention `det(T - A)`. Since `Φ` is a group, the operators of each `Representation`
are invertible and give a representation into the general linear group.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup.
(4) 7 (1974), 507–530, [§6.12, p. 523](https://doi.org/10.24033/asens.1277), where the
semisimplification is used for the reduced representation. -/
public theorem_wanted exists_semisimple_charpoly_eq
    (Φ : Type u) [Group Φ] (k : Type v) [Field k] (V : Type w)
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k Φ V) :
    ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
      (φ : Representation k Φ W),
      φ.IsSemisimpleRepresentation ∧ Module.finrank k W = Module.finrank k V ∧
        ∀ s : Φ, (φ s).charpoly = (ρ s).charpoly

end Representation
