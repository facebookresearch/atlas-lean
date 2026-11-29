/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Saturated decreasing chains in a module of finite generic rank

Let `R` be a domain with fraction field `K` and `M` an `R`-module such that `K ⊗[R] M` is a
finite-dimensional `K`-vector space. A decreasing chain of submodules `N n` of
`M` whose quotients `M ⧸ N n` are torsion free and whose intersection is `⊥` is eventually `⊥`
(`Submodule.exists_eq_bot_of_antitone_of_isTorsionFree_quotient`).

The `K`-subspaces of `K ⊗[R] M` spanned by the `N n` form a decreasing chain, which stabilizes
as `K ⊗[R] M` is Artinian, and each `N n` is recovered from its span because its quotient is
torsion free.

## Main statements

* `Submodule.mem_of_mem_localized'_of_smul_mem`: a submodule `P` that contains `m` as soon as it
  contains `s • m` for some `s ∈ S` contains every `m` whose image lies in the localization of
  `P` at `S`.
* `Submodule.exists_eq_bot_of_antitone_of_isTorsionFree_quotient`: the chain statement.

## References

* L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985), proof of
  Lemme 1.4.2 of the chapter « L'image directe », p. 129, where the injectivity of a coherent
  module into the restrictions to a decreasing family of closed subschemes is reached at a
  finite stage.
-/

@[expose] public section

open TensorProduct
open scoped Pointwise

namespace Submodule

variable {R M V : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M]
  [Module R M] [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
  (S : Submonoid R) [IsLocalization S A] (f : M →ₗ[R] V) [IsLocalizedModule S f]

/-- Let `f : M → V` be a localization of `M` at `S`, and `P` a submodule of `M` that contains
`m` whenever it contains `s • m` for some `s ∈ S`. Then an element `m` of `M` whose image `f m`
lies in the localization of `P` at `S` lies in `P`. -/
theorem mem_of_mem_localized'_of_smul_mem {P : Submodule R M}
    (hP : ∀ ⦃s : R⦄, s ∈ S → ∀ ⦃m : M⦄, s • m ∈ P → m ∈ P) {m : M}
    (hm : f m ∈ P.localized' A S f) : m ∈ P := by
  obtain ⟨x, hx, s, hxs⟩ := (mem_localized' A S f P (f m)).1 hm
  rw [IsLocalizedModule.mk'_eq_iff, Submonoid.smul_def, ← map_smul] at hxs
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S f).1 hxs
  refine hP (c * s).2 ?_
  have hcs : ((c * s : S) : R) • m = c • x := by
    rw [hc, Submonoid.smul_def, Submonoid.coe_mul, mul_smul]
  rw [hcs]
  exact P.smul_of_tower_mem c hx

end Submodule

namespace Submodule

/-- Let `R` be a domain with fraction field `K`, and `M` an `R`-module such that `K ⊗[R] M` is a
finite-dimensional `K`-vector space. Let `N 0 ≥ N 1 ≥ N 2 ≥ ⋯` be submodules of
`M` such that every quotient `M ⧸ N n` is torsion free and `⨅ n, N n = ⊥`. Then `N n = ⊥` for
all large `n`.

This is the finite stage reached in the proof of Lemme 1.4.2 of the chapter « L'image directe »
of Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985), p. 129. -/
theorem exists_eq_bot_of_antitone_of_isTorsionFree_quotient {R M : Type*} (K : Type*)
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M]
    [Module R M] [FiniteDimensional K (K ⊗[R] M)] (N : ℕ → Submodule R M) (hN : Antitone N)
    (hsat : ∀ n, Module.IsTorsionFree R (M ⧸ N n)) (hinf : ⨅ n, N n = ⊥) :
    ∃ n₀, ∀ n ≥ n₀, N n = ⊥ := by
  let S := nonZeroDivisors R
  let f := TensorProduct.mk R K M 1
  have : IsLocalizedModule S f := IsLocalization.tensorProduct_isLocalizedModule S K
  have hsmul : ∀ n ⦃s : R⦄, s ∈ S → ∀ ⦃m : M⦄, s • m ∈ N n → m ∈ N n := by
    intro n s hs m hm
    have hreg : IsSMulRegular (M ⧸ N n) s :=
      (hsat n).isSMulRegular (isRegular_iff_eq_zero_of_mul.mpr hs)
    rw [← Quotient.mk_eq_zero]
    apply hreg
    change s • Quotient.mk m = s • (0 : M ⧸ N n)
    rw [smul_zero, ← Quotient.mk_smul, (Quotient.mk_eq_zero (N n)).2 hm]
  let W : ℕ →o (Submodule K (K ⊗[R] M))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((N n).localized' K S f),
      fun _ _ h => localized'_le_localized'_of_smul_le K S f 1 (by rw [one_smul]; exact hN h)⟩
  obtain ⟨n₀, hn₀⟩ := IsArtinian.monotone_stabilizes W
  have hle : ∀ n, N n₀ ≤ N n := by
    intro n
    rcases le_total n n₀ with h | h
    · exact hN h
    · intro m hm
      refine mem_of_mem_localized'_of_smul_mem K S f (hsmul n) ?_
      have hW : (N n₀).localized' K S f = (N n).localized' K S f :=
        congrArg OrderDual.ofDual (hn₀ n h)
      rw [← hW]
      exact (mem_localized' K S f _ _).2 ⟨m, hm, 1, IsLocalizedModule.mk'_one S f m⟩
  have hbot : N n₀ = ⊥ := eq_bot_iff.2 (hinf ▸ le_iInf hle)
  exact ⟨n₀, fun n hn => eq_bot_iff.2 (hbot ▸ hN hn)⟩

end Submodule
