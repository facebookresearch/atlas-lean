/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.KummerSequence
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointGaloisInvariants
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointsDiscreteDivisible
public import MathlibExt.FieldTheory.Galois.AbsoluteGaloisGroupTopology
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.DeltaNaturality
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.KummerMap
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.ZeroIsoNaturality

/-! # The Kummer map of an elliptic curve

Let `K` be a perfect field, `W` an elliptic curve over `K` and `m ≠ 0` a natural number. The
Kummer sequence `0 → W[m] → W(K̄) → W(K̄) → 0` of discrete representations of
`Field.absoluteGaloisGroup K` (`WeierstrassCurve.kummer_contShortExact`) has a connecting map
`ContinuousCohomology.δ` from `H⁰(G_K, W(K̄))` to `H¹(G_K, W[m])`. Through Mathlib's identification
`ContinuousCohomology.zeroIso` of `H⁰` with the invariants, and the identification of the
invariant points with the points over `K` (`Point.range_baseChange_eq_fixedPoints`), it gives the
Kummer map `WeierstrassCurve.kummerMap hm : W(K) →+ H¹(G_K, W[m])`. Its kernel is `m • W(K)`
(`WeierstrassCurve.ker_kummerMap`), so it induces an injection `W(K)/mW(K) → H¹(G_K, W[m])`, and
its range is the kernel of the map `H¹(G_K, W[m]) → H¹(G_K, W(K̄))` induced by the inclusion
(`WeierstrassCurve.range_kummerMap`). Here `K̄ = AlgebraicClosure K` and
`G_K = Field.absoluteGaloisGroup K`, and cohomology groups are the underlying `ℤ`-modules of
continuous cohomology.

The points of `W` over `AlgebraicClosure K` also form the discrete divisible representation
`W.galoisPoints`, with its generic Kummer sequence and Kummer map `TopRep.kummerMap`. The
naturality of the connecting map (`ContinuousCohomology.δ_naturality`) along the comparison of the
two Kummer sequences, `WeierstrassCurve.galoisPointsTorsionByIso` on the `m`-torsion and the
identity on the points, identifies the two connecting maps
(`WeierstrassCurve.δ_galoisPoints_comp_map_galoisPointsTorsionByIso_hom`). With the identification
`WeierstrassCurve.pointsAddEquivInvariants` of the points over `K` with the invariant points, the
Kummer map of `W` is the generic Kummer map followed by the map induced by
`galoisPointsTorsionByIso` (`WeierstrassCurve.kummerMap_eq_comp`,
`WeierstrassCurve.kummerMap_apply_eq_map_kummerMap`). The kernel and the range of the Kummer map
of `W` follow from those of the generic Kummer map (`TopRep.ker_kummerMap`,
`TopRep.range_kummerMap`).
-/

@[expose] public section

open CategoryTheory TopRep
open scoped WeierstrassCurve.Affine Pointwise

universe u

namespace WeierstrassCurve

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)
  {m : ℕ}

-- The comparison of the generic Kummer sequence of `W.galoisPoints` with the Kummer sequence of
-- `W`: `galoisPointsTorsionByIso` on the `m`-torsion and the identity on the points.
private noncomputable def kummerShortComplexHom (m : ℕ) :
    W.galoisPoints.kummerShortComplex m ⟶ W.kummerShortComplex m :=
  ShortComplex.homMk (W.galoisPointsTorsionByIso m).hom (𝟙 _) (𝟙 _)
    ((W.galoisPointsTorsionByIso_hom_comp m).trans (Category.comp_id _).symm)
    (TopRep.hom_ext rfl)

-- The isomorphism of continuous cohomology induced by `galoisPointsTorsionByIso`.
private noncomputable def cohomologyTorsionByIso (m n : ℕ) :
    continuousCohomology n (W.galoisPoints.torsionBy m) ≅
      continuousCohomology n (W.galoisTorsion m) where
  hom := ContinuousCohomology.map (.id _) (W.galoisPointsTorsionByIso m).hom n
  inv := ContinuousCohomology.map (.id _) (W.galoisPointsTorsionByIso m).inv n
  hom_inv_id := (ContinuousCohomology.map_comp (.id _) (.id _) _ _ n).symm.trans
    ((congrArg (fun f => ContinuousCohomology.map (.id _) f n)
      (W.galoisPointsTorsionByIso m).hom_inv_id).trans (ContinuousCohomology.map_id _ n))
  inv_hom_id := (ContinuousCohomology.map_comp (.id _) (.id _) _ _ n).symm.trans
    ((congrArg (fun f => ContinuousCohomology.map (.id _) f n)
      (W.galoisPointsTorsionByIso m).inv_hom_id).trans (ContinuousCohomology.map_id _ n))

/-- Let `W` be an elliptic curve over a field `K` such that `Field.absoluteGaloisGroup K` is
locally compact, and let `m ≠ 0`. Then in every degree, for natural numbers `i` and `j = i + 1`,
the connecting map `Hⁱ(G_K, W(AlgebraicClosure K)) → Hʲ(G_K, W.galoisPoints.torsionBy m)` of the
generic Kummer sequence of the discrete divisible representation `W.galoisPoints`, followed by the
map on `Hʲ` induced by the isomorphism `W.galoisPointsTorsionByIso m` of the generic `m`-torsion
with the `m`-torsion points, is the connecting map `Hⁱ(G_K, W(AlgebraicClosure K)) → Hʲ(G_K, W[m])`
of the Kummer sequence of `W`. -/
theorem δ_galoisPoints_comp_map_galoisPointsTorsionByIso_hom
    [LocallyCompactSpace (Field.absoluteGaloisGroup K)] [W.IsElliptic] (hm : m ≠ 0)
    (i j : ℕ) (hij : i + 1 = j) :
    ContinuousCohomology.δ
          (W.galoisPoints.kummerShortComplex_contShortExact (𝓜 := {m | m ≠ 0}) hm) i j hij ≫
        (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
          (ContinuousCohomology.map (.id _) (W.galoisPointsTorsionByIso m).hom j) =
      ContinuousCohomology.δ (W.kummer_contShortExact hm) i j hij := by
  have h := ContinuousCohomology.δ_naturality
    (W.galoisPoints.kummerShortComplex_contShortExact (𝓜 := {m | m ≠ 0}) hm)
    (W.kummer_contShortExact hm) (W.kummerShortComplexHom m) i j hij
  refine h.trans ?_
  have e := (congrArg (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
    (ContinuousCohomology.map_id W.galoisPoints i)).trans (CategoryTheory.Functor.map_id _ _)
  exact (congrArg (· ≫ ContinuousCohomology.δ (W.kummer_contShortExact hm) i j hij) e).trans
    (Category.id_comp _)

variable [DecidableEq K] [PerfectField K]

/-- The additive equivalence, for a perfect field `K`, from the group of nonsingular points
(including the point at infinity) of the Weierstrass curve `W` over `K` to the invariants of the
representation `W.galoisPoints` of `Field.absoluteGaloisGroup K` that sends a point `P` to its base
change `Point.baseChange K (AlgebraicClosure K) P`. -/
noncomputable def pointsAddEquivInvariants :
    (W.toAffine⁄K).Point ≃+
      (TopRep.invariantsFunctor ℤ (Field.absoluteGaloisGroup K)).obj W.galoisPoints :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun P => ⟨Affine.Point.baseChange K (AlgebraicClosure K) P,
      (ContRepresentation.mem_invariants _).2
        fun σ => Affine.Point.map_baseChange (AlgEquiv.toAlgHom σ) P⟩)
      fun P Q => Subtype.ext (map_add _ P Q))
    ⟨fun P Q h => Affine.Point.map_injective (Algebra.ofId K (AlgebraicClosure K))
        (congrArg Subtype.val h),
      fun v => by
        have hv : v.1 ∈ MulAction.fixedPoints (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
            (W.toAffine⁄(AlgebraicClosure K)).Point :=
          fun σ => (ContRepresentation.mem_invariants _).1 v.2 σ
        rw [← Affine.Point.range_baseChange_eq_fixedPoints] at hv
        obtain ⟨Q, hQ⟩ := hv
        exact ⟨Q, Subtype.ext hQ⟩⟩

variable [W.IsElliptic]

/-- The Kummer map of the elliptic curve `W` over the perfect field `K` for `m ≠ 0`, from the
points of `W` over `K` to the underlying `ℤ`-module of
`continuousCohomology 1 (W.galoisTorsion m)`, the first continuous cohomology of
`Field.absoluteGaloisGroup K` with coefficients in the `m`-torsion points over
`AlgebraicClosure K`. A point `P` goes to the image, under the connecting map
`ContinuousCohomology.δ (W.kummer_contShortExact hm) 0 1 rfl` of the Kummer sequence, of the
inverse of `ContinuousCohomology.zeroIso` applied to the invariant point
`Point.baseChange K (AlgebraicClosure K) P`. -/
noncomputable def kummerMap (hm : m ≠ 0) :
    (W.toAffine⁄K).Point →+ (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (W.galoisTorsion m)) :=
  ((ContinuousCohomology.δ (W.kummer_contShortExact hm) 0 1 rfl).hom.toAddMonoidHom.comp
    (ContinuousCohomology.zeroIso
      (W.kummerShortComplex m).X₃).inv.hom.toLinearMap.toAddMonoidHom).comp
    (AddMonoidHom.mk' (fun P => ⟨Affine.Point.baseChange K (AlgebraicClosure K) P,
      (ContRepresentation.mem_invariants _).2
        fun σ => Affine.Point.map_baseChange (AlgEquiv.toAlgHom σ) P⟩)
      fun P Q => Subtype.ext (map_add _ P Q))

/-- Let `W` be an elliptic curve over a perfect field `K` and let `m ≠ 0` be a natural number.
Then the Kummer map `W.kummerMap hm` is the generic Kummer map `TopRep.kummerMap` of the discrete
divisible representation `W.galoisPoints`, after the identification `W.pointsAddEquivInvariants`
of the points over `K` with the invariant points and followed by the map on `H¹` induced by the
isomorphism `W.galoisPointsTorsionByIso m` of the generic `m`-torsion with the `m`-torsion
points. -/
theorem kummerMap_eq_comp (hm : m ≠ 0) :
    W.kummerMap hm =
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map (.id _)
          (W.galoisPointsTorsionByIso m).hom 1)).hom.toAddMonoidHom.comp
        ((W.galoisPoints.kummerMap (𝓜 := {m | m ≠ 0}) hm).comp
          W.pointsAddEquivInvariants.toAddMonoidHom) :=
  AddMonoidHom.ext fun _ => (ConcreteCategory.congr_hom
    (W.δ_galoisPoints_comp_map_galoisPointsTorsionByIso_hom hm 0 1 rfl) _).symm

/-- Let `W` be an elliptic curve over a perfect field `K` and let `m ≠ 0` be a natural number.
Then the Kummer map `W.kummerMap hm` sends a point `P` of `W` over `K` to the image, under the map
on `H¹` induced by the isomorphism `W.galoisPointsTorsionByIso m`, of the value of the generic
Kummer map `TopRep.kummerMap` of `W.galoisPoints` at the invariant point
`Point.baseChange K (AlgebraicClosure K) P`. -/
theorem kummerMap_apply_eq_map_kummerMap (hm : m ≠ 0) (P : (W.toAffine⁄K).Point) :
    W.kummerMap hm P =
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
          (ContinuousCohomology.map (.id _) (W.galoisPointsTorsionByIso m).hom 1)
        (W.galoisPoints.kummerMap (𝓜 := {m | m ≠ 0}) hm
          ⟨Affine.Point.baseChange K (AlgebraicClosure K) P,
            (ContRepresentation.mem_invariants _).2
              fun σ => Affine.Point.map_baseChange (AlgEquiv.toAlgHom σ) P⟩) :=
  DFunLike.congr_fun (W.kummerMap_eq_comp hm) P

/-- Let `W` be an elliptic curve over a perfect field `K` and let `m ≠ 0` be a natural number.
Then the kernel of the Kummer map `W.kummerMap hm` is `m • ⊤`, the subgroup of `m`-th multiples
of points of `W` over `K`. -/
theorem ker_kummerMap (hm : m ≠ 0) :
    (W.kummerMap hm).ker = m • (⊤ : AddSubgroup (W.toAffine⁄K).Point) := by
  let E := W.cohomologyTorsionByIso m 1
  have he : Function.Injective ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.hom).hom :=
    fun x y hxy => (Iso.hom_inv_id_apply ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso E)
      x).symm.trans
      ((congrArg ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso E).inv hxy).trans
        (Iso.hom_inv_id_apply ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso E) y))
  ext P
  have key : W.kummerMap hm P = ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.hom).hom
      (W.galoisPoints.kummerMap (𝓜 := {m | m ≠ 0}) hm (W.pointsAddEquivInvariants P)) :=
    DFunLike.congr_fun (W.kummerMap_eq_comp hm) P
  rw [AddMonoidHom.mem_ker, key, map_eq_zero_iff _ he, ← AddMonoidHom.mem_ker,
    W.galoisPoints.ker_kummerMap hm, AddSubgroup.mem_smul_pointwise_iff_exists,
    AddSubgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨v, -, hv⟩
    refine ⟨W.pointsAddEquivInvariants.symm v, trivial, W.pointsAddEquivInvariants.injective ?_⟩
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    exact hv
  · rintro ⟨Q, -, rfl⟩
    exact ⟨W.pointsAddEquivInvariants Q, trivial, (map_nsmul _ m Q).symm⟩

/-- Let `W` be an elliptic curve over a perfect field `K` and let `m ≠ 0` be a natural number.
Then the range of the Kummer map `W.kummerMap hm` is the kernel of the map
`H¹(G_K, W[m]) ⟶ H¹(G_K, W(AlgebraicClosure K))`, on the underlying `ℤ`-modules of continuous
cohomology of `G_K = Field.absoluteGaloisGroup K`, induced by the inclusion
`W.toAffine.torsionTopRepι (AlgebraicClosure K) m` of the `m`-torsion points. -/
theorem range_kummerMap (hm : m ≠ 0) :
    (W.kummerMap hm).range = (LinearMap.ker ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      (ContinuousCohomology.map (.id _)
        (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1)).hom).toAddSubgroup := by
  let E := W.cohomologyTorsionByIso m 1
  have h3 : E.hom ≫ ContinuousCohomology.map (.id _)
      (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1 =
        ContinuousCohomology.map (.id _) (W.galoisPoints.torsionByι m) 1 := by
    rw [← W.galoisPointsTorsionByIso_hom_comp m]
    exact (ContinuousCohomology.map_comp (.id _) (.id _) _ _ 1).symm
  have h4 : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.inv ≫
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (ContinuousCohomology.map (.id _) (W.galoisPoints.torsionByι m) 1) =
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map (.id _)
        (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1) := by
    rw [← Functor.map_comp, ← h3, Iso.inv_hom_id_assoc]
  have hι' (c) : ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      (ContinuousCohomology.map (.id _) (W.galoisPoints.torsionByι m) 1)).hom
        (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.inv).hom c) =
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map (.id _)
        (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1)).hom c :=
    congrArg (fun f => ModuleCat.Hom.hom f c) h4
  have hι (x) : ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      (ContinuousCohomology.map (.id _) (W.galoisPoints.torsionByι m) 1)).hom x =
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map (.id _)
        (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1)).hom
          (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.hom).hom x) :=
    (congrArg (fun f => ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map f).hom x) h3).symm
  have hs (y) : ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.hom).hom
      (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.inv).hom y) = y :=
    Iso.inv_hom_id_apply ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso E) y
  have h := W.galoisPoints.range_kummerMap (𝓜 := {m | m ≠ 0}) hm
  ext c
  rw [W.kummerMap_eq_comp hm, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨P, rfl⟩
    exact (hι _).symm.trans ((SetLike.ext_iff.1 h _).1 ⟨_, rfl⟩)
  · intro hc
    obtain ⟨v, hv⟩ := (SetLike.ext_iff.1 h
      (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.inv).hom c)).2 ((hι' c).trans hc)
    exact ⟨W.pointsAddEquivInvariants.symm v,
      (congrArg (fun z => ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.hom).hom
          (W.galoisPoints.kummerMap (𝓜 := {m | m ≠ 0}) hm z))
        (W.pointsAddEquivInvariants.apply_symm_apply v)).trans
          ((congrArg ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map E.hom).hom hv).trans (hs c))⟩

end WeierstrassCurve
