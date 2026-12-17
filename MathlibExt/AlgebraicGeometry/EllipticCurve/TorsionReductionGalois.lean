/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from
`ZInQKernel/Contrib/OneProof/Ms7TS/Reduction.lean`
(https://github.com/Deicyde/diophantine-z-q), compared with the source file at commit
`da12dc6bb96c11475f537fada92c3ed37f178376`.
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0.
-/

module

public import MathlibExt.Algebra.Module.Torsion.TateModule
public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionReduction

import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality

/-!
# Reduction of torsion points: Galois equivariance, bijectivity and Tate modules

Let `F → K` and `k → L` be fields, `O` a valuation subring of `K`, `W` a good model over `F` at `O`
(`hW : W.IsGoodModel O`), `Er` a Weierstrass curve over `k`, and `ρ : O →+* L` a ring homomorphism
carrying the `O`-form of `W` to `Er` over `L` (`hρ : hW.model.toAffine.map ρ = Er⁄L`), as in
`AlgebraicGeometry/EllipticCurve/TorsionReduction`, which defines the reduction map
`hW.reducePoint hρ : W(K) → Er(L)` and shows that it is an injective homomorphism on the `n`-torsion
for every natural number `n` that is a unit of `O`. This file shows:

* `WeierstrassCurve.IsGoodModel.reducePoint_map`: reduction carries the action of an
  `F`-algebra endomorphism `σ` of `K` with `O.comap σ = O` to the action of a `k`-algebra
  endomorphism `τ` of `L` that is compatible with `σ` through `ρ`.
* `WeierstrassCurve.IsGoodModel.reduceTorsion_bijective`: if `K` and `L` are algebraically closed,
  reduction is bijective on the `n`-torsion, for `n` a unit of `O`; `reduceTorsionEquiv` is the
  resulting isomorphism `W(K)[n] ≃+ Er(L)[n]`.
* `WeierstrassCurve.IsGoodModel.reduceTateModule`: if `K` and `L` are algebraically closed and `ℓ`
  is a prime that is a unit of `O`, reduction induces a `ℤ_ℓ`-linear isomorphism of `ℓ`-adic Tate
  modules `T_ℓ(W(K)) ≃ T_ℓ(Er(L))`, compatible with the actions of `σ` and `τ`
  (`reduceTateModule_map`).
* `MathlibExt.Algebra.Module.Torsion.TateModule.linearEquivOfLevels`: compatible isomorphisms of the
  torsion levels `A[p^n] ≃+ B[p^n]` give a `ℤ_p`-linear isomorphism of Tate modules.

Bijectivity compares the injective reduction map with the count `#W(K)[n] = n²` for `n`
invertible in `O`, over an algebraically closed field
(`WeierstrassCurve.card_torsion_of_isAlgClosed`).

## References

* [J. S. Milne, *Elliptic Curves* (Chapter III, §3, pp. 99–100, and Chapter V, §8, proof of
  Proposition 8.3, p. 224)][milne2006elliptic]: on pp. 99–100, for an elliptic curve `E` over an
  algebraically closed field `k` and a prime `ℓ` different from the characteristic of `k`,
  `E(k)_{ℓ^n} ≈ (ℤ/ℓ^nℤ)²`, and the Tate module `T_ℓ E = lim E(k)_{ℓ^n}` is a free `ℤ_ℓ`-module
  of rank `2` with `T_ℓ E / ℓ^n T_ℓ E ≃ E(k)_{ℓ^n}`; in the proof on p. 224, for an elliptic curve
  `E` over `ℚ` with good reduction `E_p` at a prime `p ≠ ℓ`, reducing points (`P ↦ P̄`) gives an
  isomorphism `T_ℓ E ≃ T_ℓ E_p`, and a Frobenius element at `p` acts on `T_ℓ E` exactly as the
  arithmetic Frobenius `x ↦ x^p` of the algebraic closure of `𝔽_p` does.
-/

public section

noncomputable section

open WeierstrassCurve.Affine

namespace MathlibExt.Algebra.Module.Torsion.TateModule

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private theorem levelProj_smul (a : ℤ_[p]) (x : _root_.TateModule p A) (n : ℕ) :
    levelProj n (a • x) = ((a.appr n : ℕ) : ℤ) • levelProj n x :=
  Subtype.ext (_root_.TateModule.smul_apply a x n)

/-- **Compatible isomorphisms of the torsion levels give a `ℤ_p`-linear isomorphism of Tate
modules.** For a prime `p` and additive commutative groups `A` and `B`, let
`e n : A[p^n] ≃+ B[p^n]` be isomorphisms of the torsion levels that commute with the transition
maps (multiplication by `p`, `tateModuleTransition`). Then the levelwise maps form a `ℤ_p`-linear
isomorphism `TateModule p A ≃ₗ[ℤ_[p]] TateModule p B`
(`levelProj_linearEquivOfLevels`). -/
def linearEquivOfLevels (e : ∀ n, TateModuleLevel p A n ≃+ TateModuleLevel p B n)
    (he : ∀ n x, tateModuleTransition p B n (e (n + 1) x) = e n (tateModuleTransition p A n x)) :
    _root_.TateModule p A ≃ₗ[ℤ_[p]] _root_.TateModule p B where
  toFun x := ofLevels (fun n ↦ e n (levelProj n x)) fun n ↦ by rw [he, levelProj_succ]
  invFun y := ofLevels (fun n ↦ (e n).symm (levelProj n y)) fun n ↦ by
    apply (e n).injective
    rw [← he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, levelProj_succ]
  left_inv x := ext_levelProj fun n ↦ by simp
  right_inv y := ext_levelProj fun n ↦ by simp
  map_add' x y := ext_levelProj fun n ↦ by simp
  map_smul' a x := ext_levelProj fun n ↦ by
    simp only [levelProj_ofLevels, levelProj_smul, map_zsmul, RingHom.id_apply]

/-- **`linearEquivOfLevels` is the given isomorphism on each torsion level.** For a prime `p`,
additive commutative groups `A` and `B`, and isomorphisms `e n : A[p^n] ≃+ B[p^n]` compatible with
the transition maps (`he`), the projection of `linearEquivOfLevels e he x` to the level `B[p^n]` is
`e n` applied to the projection of `x`. -/
theorem levelProj_linearEquivOfLevels (e : ∀ n, TateModuleLevel p A n ≃+ TateModuleLevel p B n)
    (he : ∀ n x, tateModuleTransition p B n (e (n + 1) x) = e n (tateModuleTransition p A n x))
    (x : _root_.TateModule p A) (n : ℕ) :
    levelProj n (linearEquivOfLevels e he x) = e n (levelProj n x) :=
  (rfl)

end MathlibExt.Algebra.Module.Torsion.TateModule

namespace WeierstrassCurve

private theorem isElliptic_of_isElliptic_baseChange {k L : Type*} [Field k] [Field L]
    [Algebra k L] {E : WeierstrassCurve k} (h : (E⁄L).IsElliptic) : E.IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  intro h0
  have h' := h.isUnit
  rw [show (E⁄L).Δ = algebraMap k L E.Δ from map_Δ _ _, h0, map_zero] at h'
  exact not_isUnit_zero h'

namespace IsGoodModel

open MathlibExt.Algebra.Module.Torsion

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {O : ValuationSubring K}
  {W : WeierstrassCurve F} {k L : Type*} [Field k] [Field L] [Algebra k L]
  {hW : W.IsGoodModel O} {Er : WeierstrassCurve k} {ρ : O →+* L}
  (hρ : hW.model.toAffine.map ρ = Er⁄L)

omit [Algebra F K] in
private theorem isUnit_natCast {n : ℕ} (hn : (n : K) ∉ O.nonunits) : IsUnit (n : O) := by
  rw [O.valuation_eq_one_iff]
  refine le_antisymm (O.valuation_le_one _) (not_lt.mp fun h ↦ hn ?_)
  rw [ValuationSubring.mem_nonunits_iff]
  simpa using h

include hρ

/-- **Reduction commutes with field endomorphisms that preserve `O`.** In the setting of
`IsGoodModel.reducePoint` (fields `F → K` and `k → L`, a valuation subring `O` of `K`,
`hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), let `σ` be
an `F`-algebra endomorphism of `K` with `O.comap σ = O` (an element `x` of `K` lies in `O` exactly
when `σ x` does), and `τ` a `k`-algebra endomorphism of `L` with `ρ (σ o) = τ (ρ o)` for every
`o ∈ O`. Then for every point `P` of `W⁄K`, `reducePoint hρ (σ P) = τ (reducePoint hρ P)`, where
`σ` and `τ` act on points through `WeierstrassCurve.Affine.Point.map`. -/
theorem reducePoint_map [DecidableEq K] [DecidableEq L] (σ : K →ₐ[F] K)
    (hσ : O.comap (σ : K →+* K) = O) (τ : L →ₐ[k] L)
    (hτ : ∀ (o : O) (h : σ o ∈ O), ρ ⟨σ o, h⟩ = τ (ρ o)) (P : W⟮K⟯) :
    reducePoint hρ (Point.map (W' := W) σ P) = Point.map (W' := Er) τ (reducePoint hρ P) := by
  have hmem : ∀ x : K, σ x ∈ O ↔ x ∈ O := fun x ↦ by
    conv_rhs => rw [← hσ]
    exact ValuationSubring.mem_comap.symm
  rcases P with _ | ⟨x, y, h⟩
  · change reducePoint hρ (Point.map (W' := W) σ 0) = Point.map (W' := Er) τ (reducePoint hρ 0)
    rw [map_zero, reducePoint_zero, map_zero]
  · by_cases hx : x ∈ O
    · rw [Point.map_some, reducePoint_some hρ _ ((hmem x).mpr hx), reducePoint_some hρ h hx,
        Point.map_some, Point.some.injEq]
      exact ⟨hτ ⟨x, hx⟩ _, hτ ⟨y, hW.y_mem h.1 hx⟩ _⟩
    · rw [Point.map_some, reducePoint_some_of_not_mem hρ _ (fun h' ↦ hx ((hmem x).mp h')),
        reducePoint_some_of_not_mem hρ h hx, map_zero]

/-- **Over algebraically closed fields, reduction is bijective on torsion of order a unit of `O`.**
In the setting of `IsGoodModel.reduceTorsion` (fields `F → K` and `k → L`, a valuation subring `O`
of `K`, `hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`),
suppose that `K` and `L` are algebraically closed, and let `n` be a natural number that is a unit of
`O` (`(n : K) ∉ O.nonunits`). Then `reduceTorsion hρ hn : W(K)[n] →+ Er(L)[n]` is bijective: it is
injective, and both groups have `n²` elements.

Source: [J. S. Milne, *Elliptic Curves* (Chapter V, §8, proof of Proposition 8.3,
p. 224)][milne2006elliptic], where, for an elliptic curve `E` over `ℚ` with good reduction `E_p` at
a prime `p ≠ ℓ`, reducing points gives an isomorphism `T_ℓ E ≃ T_ℓ E_p`. On the quotients
`T_ℓ E / ℓ^m T_ℓ E ≃ E(ℚ^al)_{ℓ^m}` (Chapter III, §3, p. 100) this is the bijectivity of reduction
on `ℓ^m`-torsion, the case `K = ℚ^al`, `O` a valuation ring of `ℚ^al` over `p`, `L = 𝔽_p^al` and
`n = ℓ^m` of this theorem. The statement for every `n` that is a unit of `O` is not stated there. -/
theorem reduceTorsion_bijective [IsAlgClosed K] [IsAlgClosed L] [DecidableEq K] [DecidableEq L]
    {n : ℕ} (hn : (n : K) ∉ O.nonunits) : Function.Bijective (reduceTorsion hρ hn) := by
  have hu := isUnit_natCast (O := O) hn
  have hK : (n : K) ≠ 0 := by simpa using (hu.map O.subtype).ne_zero
  have hL : (n : L) ≠ 0 := by simpa using (hu.map ρ).ne_zero
  have : W.IsElliptic := isElliptic_of_isElliptic_baseChange hW.isElliptic
  have : Er.IsElliptic :=
    isElliptic_of_isElliptic_baseChange (hW.isElliptic_of_model_map_eq hρ)
  have cK := card_torsion_of_isAlgClosed (K := K) W hK
  have cL := card_torsion_of_isAlgClosed (K := L) Er hL
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hK Nat.cast_zero
  have : Finite (Submodule.torsionBy ℤ Er⟮L⟯ n) :=
    Nat.finite_of_card_ne_zero (by rw [cL]; positivity)
  exact (reduceTorsion_injective hρ hn).bijective_of_nat_card_le (by rw [cK, cL])

/-- **Over algebraically closed fields, reduction is an isomorphism on torsion of order a unit of
`O`.** In the setting of `IsGoodModel.reduceTorsion` (fields `F → K` and `k → L`, a valuation
subring `O` of `K`, `hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for
`ρ : O →+* L`), with `K` and `L` algebraically closed and `n` a natural number that is a unit of
`O` (`(n : K) ∉ O.nonunits`): the isomorphism `W(K)[n] ≃+ Er(L)[n]` given by reduction
(`reduceTorsion_bijective`). -/
def reduceTorsionEquiv [IsAlgClosed K] [IsAlgClosed L] [DecidableEq K] [DecidableEq L] {n : ℕ}
    (hn : (n : K) ∉ O.nonunits) :
    Submodule.torsionBy ℤ W⟮K⟯ n ≃+ Submodule.torsionBy ℤ Er⟮L⟯ n :=
  AddEquiv.ofBijective (reduceTorsion hρ hn) (reduceTorsion_bijective hρ hn)

/-- **`reduceTorsionEquiv` on underlying points, over algebraically closed fields.** In the setting
of `IsGoodModel.reduceTorsionEquiv` (`K` and `L` algebraically closed, `n` a unit of `O`), the
image of an `n`-torsion point `P` is `reducePoint hρ P`. -/
theorem coe_reduceTorsionEquiv [IsAlgClosed K] [IsAlgClosed L] [DecidableEq K] [DecidableEq L]
    {n : ℕ} (hn : (n : K) ∉ O.nonunits) (P : Submodule.torsionBy ℤ W⟮K⟯ n) :
    (reduceTorsionEquiv hρ hn P : Er⟮L⟯) = reducePoint hρ P :=
  coe_reduceTorsion hρ hn P

section TateModule

variable [IsAlgClosed K] [IsAlgClosed L] [DecidableEq K] [DecidableEq L] {ℓ : ℕ} [Fact ℓ.Prime]

omit hρ [Algebra F K] [IsAlgClosed K] [IsAlgClosed L] [DecidableEq K] [DecidableEq L]
  [Fact ℓ.Prime] in
private theorem pow_notMem_nonunits (hℓ : (ℓ : K) ∉ O.nonunits) (m : ℕ) :
    ((ℓ ^ m : ℕ) : K) ∉ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at hℓ ⊢
  rw [Nat.cast_pow, map_pow]
  exact one_le_pow₀ hℓ

private def levelEquiv (hℓ : (ℓ : K) ∉ O.nonunits) (m : ℕ) :
    TateModuleLevel ℓ W⟮K⟯ m ≃+ TateModuleLevel ℓ Er⟮L⟯ m :=
  reduceTorsionEquiv hρ (pow_notMem_nonunits hℓ m)

omit [Fact ℓ.Prime] in
private theorem coe_levelEquiv (hℓ : (ℓ : K) ∉ O.nonunits) (m : ℕ)
    (x : TateModuleLevel ℓ W⟮K⟯ m) :
    (levelEquiv hρ hℓ m x : Er⟮L⟯) = reducePoint hρ (x : W⟮K⟯) :=
  coe_reduceTorsionEquiv hρ (pow_notMem_nonunits hℓ m) x

omit [Fact ℓ.Prime] in
private theorem levelEquiv_transition (hℓ : (ℓ : K) ∉ O.nonunits) (m : ℕ)
    (x : TateModuleLevel ℓ W⟮K⟯ (m + 1)) :
    tateModuleTransition ℓ Er⟮L⟯ m (levelEquiv hρ hℓ (m + 1) x) =
      levelEquiv hρ hℓ m (tateModuleTransition ℓ W⟮K⟯ m x) := by
  apply Subtype.ext
  rw [tateModuleTransition_apply, coe_levelEquiv, coe_levelEquiv, tateModuleTransition_apply]
  have h := congrArg Subtype.val
    (map_nsmul (reduceTorsion hρ (pow_notMem_nonunits hℓ (m + 1)))
      ℓ (⟨x, x.2⟩ : Submodule.torsionBy ℤ W⟮K⟯ ((ℓ ^ (m + 1) : ℕ) : ℤ)))
  simp only [coe_reduceTorsion, AddSubmonoidClass.coe_nsmul] at h
  exact h.symm

/-- **Over algebraically closed fields, reduction is an isomorphism of `ℓ`-adic Tate modules, for a
prime `ℓ` that is a unit of `O`.** In the setting of `IsGoodModel.reduceTorsion` (fields `F → K`
and `k → L`, a valuation subring `O` of `K`, `hW : W.IsGoodModel O`, and
`hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), suppose that `K` and `L` are
algebraically closed, and let `ℓ` be a prime that is a unit of `O` (`(ℓ : K) ∉ O.nonunits`). The
reduction isomorphisms `W(K)[ℓ^m] ≃+ Er(L)[ℓ^m]` (`reduceTorsionEquiv`) commute with
multiplication by `ℓ`, and so give a `ℤ_ℓ`-linear isomorphism `T_ℓ(W(K)) ≃ T_ℓ(Er(L))` of Tate
modules, which is reduction on each level (`coe_levelProj_reduceTateModule`).

Source: [J. S. Milne, *Elliptic Curves* (Chapter V, §8, proof of Proposition 8.3,
p. 224)][milne2006elliptic]: for an elliptic curve `E` over `ℚ` with good reduction `E_p` at a
prime `p ≠ ℓ`, reducing points (`P ↦ P̄`) gives an isomorphism `T_ℓ E ≃ T_ℓ E_p`. This is the case
`K = ℚ^al`, `O` a valuation ring of `ℚ^al` over `p` and `L = 𝔽_p^al` of this definition; the Tate
modules are those of Chapter III, §3, pp. 99–100. -/
def reduceTateModule (hℓ : (ℓ : K) ∉ O.nonunits) :
    TateModule ℓ W⟮K⟯ ≃ₗ[ℤ_[ℓ]] TateModule ℓ Er⟮L⟯ :=
  TateModule.linearEquivOfLevels (levelEquiv hρ hℓ) (levelEquiv_transition hρ hℓ)

/-- **`reduceTateModule` is reduction on each torsion level.** In the setting of
`IsGoodModel.reduceTateModule` (`K` and `L` algebraically closed, `ℓ` a prime that is a unit of
`O`), the projection of `reduceTateModule hρ hℓ x` to the level `Er(L)[ℓ^m]` is the reduction of
the projection of `x` to `W(K)[ℓ^m]`. -/
theorem coe_levelProj_reduceTateModule (hℓ : (ℓ : K) ∉ O.nonunits) (x : TateModule ℓ W⟮K⟯)
    (m : ℕ) :
    (TateModule.levelProj m (reduceTateModule hρ hℓ x) : Er⟮L⟯) =
      reducePoint hρ (TateModule.levelProj m x : W⟮K⟯) := by
  rw [reduceTateModule, TateModule.levelProj_linearEquivOfLevels, coe_levelEquiv]

/-- **Reduction of Tate modules commutes with field endomorphisms that preserve `O`.** In the
setting of `IsGoodModel.reduceTateModule` (`K` and `L` algebraically closed, `ℓ` a prime that is a
unit of `O`), let `σ` be an `F`-algebra endomorphism of `K` with `O.comap σ = O` and `τ` a
`k`-algebra endomorphism of `L` with `ρ (σ o) = τ (ρ o)` for every `o ∈ O`. Then
`reduceTateModule hρ hℓ` carries the map of Tate modules induced by `σ` (through
`WeierstrassCurve.Affine.Point.map` and `TateModule.mapLinearMap`) to the one induced by `τ`. For a
Frobenius element at `p` and the Frobenius of `𝔽_p^al`, this is the compatibility used in the proof
cited below.

Source: [J. S. Milne, *Elliptic Curves* (Chapter V, §8, proof of Proposition 8.3,
p. 224)][milne2006elliptic]. -/
theorem reduceTateModule_map (hℓ : (ℓ : K) ∉ O.nonunits) (σ : K →ₐ[F] K)
    (hσ : O.comap (σ : K →+* K) = O) (τ : L →ₐ[k] L)
    (hτ : ∀ (o : O) (h : σ o ∈ O), ρ ⟨σ o, h⟩ = τ (ρ o)) (x : TateModule ℓ W⟮K⟯) :
    reduceTateModule hρ hℓ (TateModule.mapLinearMap (Point.map (W' := W) σ) x) =
      TateModule.mapLinearMap (Point.map (W' := Er) τ) (reduceTateModule hρ hℓ x) := by
  refine TateModule.ext_levelProj fun m ↦ Subtype.ext ?_
  rw [coe_levelProj_reduceTateModule, TateModule.mapLinearMap_apply,
    TateModule.mapLinearMap_apply, TateModule.coe_levelProj_map, TateModule.coe_levelProj_map,
    coe_levelProj_reduceTateModule, reducePoint_map hρ σ hσ τ hτ]

end TateModule

end IsGoodModel

end WeierstrassCurve
