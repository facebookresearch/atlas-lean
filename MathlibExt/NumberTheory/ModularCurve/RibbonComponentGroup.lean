/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
-/

/-
Adapted from https://github.com/anthropics/fermats-last-theorem, compared with the
source files at commit `6e837e75355538c7f80bab5b956861e86c4eacc2`:
`Definitions/Def_CerednikDrinfeld_Ribbon.lean` and
`Definitions/Def_ModularCurve_ComponentGroup.lean`.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
Adaptations copyright (c) Meta Platforms, Inc. and affiliates, under the
license in the root LICENSE file.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.PNat.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Combinatorics.SimpleGraph.SchottkyTreeAction
public import MathlibExt.NumberTheory.ModularCurve.ComponentGroup
public import MathlibExt.NumberTheory.ModularCurve.RibbonKernel

@[expose] public section

namespace CerednikDrinfeld

open ModularCurve

variable {E V : Type*}

/-- **Ribbon component group.** The cokernel of the ribbon Gram map. -/
abbrev ribbonComponentGroup [Fintype E] [DecidableEq V]
    (D : DegeneracyData E V) :=
  Module.Dual ℤ ↥(ribbonKernel D) ⧸ LinearMap.range (ribbonGram D)

/-- **Projection to the ribbon component group.** The projection from the dual of the ribbon kernel
to the ribbon component group. -/
abbrev ribbonComponentGroupProj [Fintype E] [DecidableEq V]
    (D : DegeneracyData E V) :
    Module.Dual ℤ ↥(ribbonKernel D) →ₗ[ℤ] ribbonComponentGroup D :=
  (LinearMap.range (ribbonGram D)).mkQ

/-- **Adjoint pairs preserve the Gram image.** An adjoint pair of endomorphisms of the ribbon kernel
preserves the range of the ribbon Gram map under the dual map. -/
theorem ribbonGram_range_map_dualMap_le [Fintype E] [DecidableEq V]
    (D : DegeneracyData E V)
    (A B : ribbonKernel D →ₗ[ℤ] ribbonKernel D)
    (hadj : ∀ x y : ribbonKernel D,
      ribbonGram D (A x) y = ribbonGram D x (B y)) :
    (LinearMap.range (ribbonGram D)).map B.dualMap ≤
      LinearMap.range (ribbonGram D) := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hf
  refine LinearMap.mem_range.mpr ⟨A x, ?_⟩
  ext y
  rw [LinearMap.dualMap_apply]
  exact hadj x y

/-- **Endomorphism of the ribbon component group.** The endomorphism induced by an adjoint pair:
`hadj` makes `B` the adjoint of `A` for the ribbon Gram pairing, and the map is induced by the dual
of `B`. For a Hecke endomorphism `heckeKernelMap H ℓ` the adjoint is an extra hypothesis: the fields
of `HeckeData` do not provide one. -/
def ribbonComponentGroupMap [Fintype E] [DecidableEq V]
    (D : DegeneracyData E V)
    (A B : ribbonKernel D →ₗ[ℤ] ribbonKernel D)
    (hadj : ∀ x y : ribbonKernel D,
      ribbonGram D (A x) y = ribbonGram D x (B y)) :
    ribbonComponentGroup D →ₗ[ℤ] ribbonComponentGroup D :=
  (LinearMap.range (ribbonGram D)).mapQ
    (LinearMap.range (ribbonGram D)) B.dualMap
    (fun _ hf => ribbonGram_range_map_dualMap_le D A B hadj
      (Submodule.mem_map_of_mem hf))

variable {E₁ V₁ E₂ V₂ : Type*}

/-- **Matching of Hecke packages.** Equivalences of edges and of vertices that intertwine the two
degeneracy maps and preserve the widths, with a finite set `bad` of primes: at every prime outside
`bad` the edge relabelling intertwines the edge Hecke matrices `T ℓ` of the two packages, and at the
primes in `bad` it intertwines them on the ribbon kernel. Only the edge matrices are compared: the
vertex matrices `Tv` are not constrained, so packages with different vertex matrices can match. The
set `bad` is independent of the bad sets `H₁.S` and `H₂.S` of the two packages. -/
structure Matching [Fintype E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [Fintype V₂] [DecidableEq V₂]
    {D₁ : DegeneracyData E₁ V₁} {D₂ : DegeneracyData E₂ V₂}
    (H₁ : HeckeData D₁) (H₂ : HeckeData D₂) where
  /-- The edge equivalence. -/
  eE : E₁ ≃ E₂
  /-- The vertex equivalence. -/
  eV : V₁ ≃ V₂
  /-- Compatibility with the first vertex map. -/
  map_a : ∀ e, D₂.a (eE e) = eV (D₁.a e)
  /-- Compatibility with the second vertex map. -/
  map_b : ∀ e, D₂.b (eE e) = eV (D₁.b e)
  /-- Compatibility with the widths. -/
  map_w : ∀ e, D₂.w (eE e) = D₁.w e
  /-- The primes at which the edge Hecke matrices need to be intertwined only on the ribbon
  kernel. This set is independent of the bad sets of the two packages. -/
  bad : Finset Nat.Primes
  /-- Away from `bad`, the edge relabelling intertwines the edge Hecke matrices of the two
  packages. -/
  away_intertwine : ∀ ℓ : Nat.Primes, ℓ ∉ bad → ∀ x : E₁ → ℤ,
    (H₂.T ℓ).mulVecLin (x ∘ eE.symm) =
      ((H₁.T ℓ).mulVecLin x) ∘ eE.symm
  /-- At the primes in `bad`, the edge relabelling intertwines the edge Hecke matrices on
  the ribbon kernel. -/
  bad_kernel_intertwine : ∀ ℓ : Nat.Primes, ℓ ∈ bad →
    ∀ x ∈ ribbonKernel D₁,
      (H₂.T ℓ).mulVecLin (x ∘ eE.symm) =
        ((H₁.T ℓ).mulVecLin x) ∘ eE.symm

end CerednikDrinfeld
