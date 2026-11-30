/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramified
public import Mathlib.FieldTheory.Galois.Basic

/-!
# The maximal unramified subextension of a Galois extension is Galois

Let `A` be a commutative ring and `L / K` a field extension such that the map `A → L` factors as
`A → K → L`. The maximal unramified subextension of `L / K` relative to `A`
(`IntermediateField.maximalUnramifiedSubextension`) is stable under every `K`-automorphism of `L`
(`IntermediateField.map_maximalUnramifiedSubextension`). So it is normal over `K` when `L / K` is
normal, and Galois over `K` when `L / K` is Galois, not necessarily finite.

For a field `K` complete for a discrete valuation, its valuation ring `A = 𝒪_K` and a separable
closure `L = K^s` of `K`, this says that the maximal unramified extension `K^ur` of `K` in `K^s` is
Galois over `K`.

## Main results

* `IntermediateField.normal_maximalUnramifiedSubextension`: normality over `K` for `L / K` normal.
* `IntermediateField.isGalois_maximalUnramifiedSubextension`: `IsGalois` over `K` for `L / K`
  Galois.

Both are registered as instances, so that type class inference finds them, as for Mathlib's
`separableClosure.isGalois`; they stay theorems so that each keeps its page.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.2,
  p. 24, the maximal unramified extension `K^ur` of `K` in `K^s`.
-/

@[expose] public section

namespace IntermediateField

variable (A K L : Type*) [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L]
  [Algebra K L] [IsScalarTower A K L]

/-- **The maximal unramified subextension of a normal extension is normal.** Let `A` be a
commutative ring and `L / K` a normal field extension such that the map `A → L` factors as
`A → K → L`. Then the maximal unramified subextension of `L / K` relative to `A` is normal over
`K`. -/
theorem normal_maximalUnramifiedSubextension [Normal K L] :
    Normal K (maximalUnramifiedSubextension A K L) :=
  normal_iff_forall_map_eq'.mpr fun σ ↦ map_maximalUnramifiedSubextension σ

/-- **The maximal unramified subextension of a Galois extension is Galois.** Let `A` be a
commutative ring and `L / K` a Galois extension, not necessarily finite, such that the map
`A → L` factors as `A → K → L`. Then the maximal unramified subextension of `L / K` relative to
`A` is Galois over `K`. -/
theorem isGalois_maximalUnramifiedSubextension [IsGalois K L] :
    IsGalois K (maximalUnramifiedSubextension A K L) :=
  have := Algebra.isSeparable_tower_bot_of_isSeparable K (maximalUnramifiedSubextension A K L) L
  have := normal_maximalUnramifiedSubextension A K L
  IsGalois.mk

attribute [instance] normal_maximalUnramifiedSubextension isGalois_maximalUnramifiedSubextension

end IntermediateField
