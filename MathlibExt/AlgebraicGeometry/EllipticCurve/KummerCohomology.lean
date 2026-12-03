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
continuous cohomology. The kernel is computed with the naturality of `zeroIso`
(`ContinuousCohomology.map_id_comp_zeroIso_hom`).

The points of `W` over `AlgebraicClosure K` also form the discrete divisible representation
`W.galoisPoints`, with its generic Kummer sequence and Kummer map `TopRep.kummerMap`. The
naturality of the connecting map (`ContinuousCohomology.δ_naturality`) along the comparison of the
two Kummer sequences, `WeierstrassCurve.galoisPointsTorsionByIso` on the `m`-torsion and the
identity on the points, identifies the two connecting maps
(`WeierstrassCurve.δ_galoisPoints_comp_map_galoisPointsTorsionByIso_hom`). With the identification
`WeierstrassCurve.pointsAddEquivInvariants` of the points over `K` with the invariant points, the
Kummer map of `W` is the generic Kummer map followed by the map induced by
`galoisPointsTorsionByIso` (`WeierstrassCurve.kummerMap_eq_comp`,
`WeierstrassCurve.kummerMap_apply_eq_map_kummerMap`).
-/

@[expose] public section

open CategoryTheory TopRep
open scoped WeierstrassCurve.Affine Pointwise

universe u

namespace WeierstrassCurve

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)
  {m : ℕ}

-- The map on `H⁰` induced by multiplication by `m` is multiplication by `m` on invariants.
private lemma zeroIso_hom_map_g (x : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
    (continuousCohomology 0 (W.kummerShortComplex m).X₂)) :
    ((ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₃).hom
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (ContinuousCohomology.map (.id _) (W.kummerShortComplex m).g 0) x)).1 =
      (m : ℤ) • ((ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₂).hom x).1 :=
  congrArg Subtype.val (ConcreteCategory.congr_hom
    (ContinuousCohomology.map_id_comp_zeroIso_hom (W.kummerShortComplex m).g) x)

-- The comparison of the generic Kummer sequence of `W.galoisPoints` with the Kummer sequence of
-- `W`: `galoisPointsTorsionByIso` on the `m`-torsion and the identity on the points.
private noncomputable def kummerShortComplexHom (m : ℕ) :
    W.galoisPoints.kummerShortComplex m ⟶ W.kummerShortComplex m :=
  ShortComplex.homMk (W.galoisPointsTorsionByIso m).hom (𝟙 _) (𝟙 _)
    ((W.galoisPointsTorsionByIso_hom_comp m).trans (Category.comp_id _).symm)
    (TopRep.hom_ext rfl)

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

-- The base change of points from `K` to the algebraic closure is injective.
private lemma baseChange_injective :
    Function.Injective (Affine.Point.baseChange (W' := W.toAffine) K (AlgebraicClosure K)) :=
  fun _ _ h => W.pointsAddEquivInvariants.injective (Subtype.ext h)

-- An invariant point over the algebraic closure is the base change of a point over `K`.
private lemma exists_baseChange_eq (v : W.galoisPoints.ρ.invariants) :
    ∃ Q : (W.toAffine⁄K).Point, Affine.Point.baseChange K (AlgebraicClosure K) Q = v.1 :=
  (W.pointsAddEquivInvariants.surjective v).imp fun _ h => congrArg Subtype.val h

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
  have hS := W.kummer_contShortExact hm
  ext P
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_smul_pointwise_iff_exists]
  constructor
  · intro hP
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (ContinuousCohomology.mapShortComplex₃_exact hS (i := 0) rfl) _ hP
    obtain ⟨Q, hQ⟩ := W.exists_baseChange_eq ((ContinuousCohomology.zeroIso _).hom x)
    refine ⟨Q, trivial, W.baseChange_injective ?_⟩
    have h1 : (ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₃).hom
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
          (ContinuousCohomology.map (.id _) (W.kummerShortComplex m).g 0) x) =
        ⟨Affine.Point.baseChange K (AlgebraicClosure K) P,
          (ContRepresentation.mem_invariants _).2
            fun σ => Affine.Point.map_baseChange (AlgEquiv.toAlgHom σ) P⟩ :=
      (congrArg (fun z => (ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₃).hom z)
        hx).trans (Iso.inv_hom_id_apply _ _)
    exact (show Affine.Point.baseChange K (AlgebraicClosure K) (m • Q) =
        (m : ℤ) • Affine.Point.baseChange K (AlgebraicClosure K) Q by
          rw [map_nsmul, natCast_zsmul]).trans
      ((congrArg (fun p => (m : ℤ) • p) hQ).trans
        ((W.zeroIso_hom_map_g x).symm.trans (congrArg Subtype.val h1)))
  · rintro ⟨Q, -, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology 0 (W.kummerShortComplex m).X₂),
        (ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₂).hom y =
          ⟨Affine.Point.baseChange K (AlgebraicClosure K) Q,
            (ContRepresentation.mem_invariants _).2
              fun σ => Affine.Point.map_baseChange (AlgEquiv.toAlgHom σ) Q⟩ :=
      ⟨_, Iso.inv_hom_id_apply _ _⟩
    have h2 : (ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₃).hom
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
          (ContinuousCohomology.map (.id _) (W.kummerShortComplex m).g 0) y) =
        ⟨Affine.Point.baseChange K (AlgebraicClosure K) (m • Q),
          (ContRepresentation.mem_invariants _).2
            fun σ => Affine.Point.map_baseChange (AlgEquiv.toAlgHom σ) (m • Q)⟩ := by
      refine Subtype.ext ((W.zeroIso_hom_map_g y).trans
        ((congrArg (fun p => (m : ℤ) • Subtype.val p) hy).trans ?_))
      exact (show (m : ℤ) • Affine.Point.baseChange K (AlgebraicClosure K) Q =
        Affine.Point.baseChange K (AlgebraicClosure K) (m • Q) by
          rw [map_nsmul, natCast_zsmul])
    have h3 := (Iso.hom_inv_id_apply (ContinuousCohomology.zeroIso _) _).symm.trans
      (congrArg (fun z => (ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₃).inv z) h2)
    refine (congrArg (fun z => ContinuousCohomology.δ hS 0 1 rfl z) h3.symm).trans ?_
    have hz := ConcreteCategory.congr_hom
      (ContinuousCohomology.mapShortComplex₃ hS (i := 0) rfl).zero y
    rw [ConcreteCategory.comp_apply] at hz
    exact hz.trans (LinearMap.zero_apply y)

/-- Let `W` be an elliptic curve over a perfect field `K` and let `m ≠ 0` be a natural number.
Then the range of the Kummer map `W.kummerMap hm` is the kernel of the map
`H¹(G_K, W[m]) ⟶ H¹(G_K, W(AlgebraicClosure K))`, on the underlying `ℤ`-modules of continuous
cohomology of `G_K = Field.absoluteGaloisGroup K`, induced by the inclusion
`W.toAffine.torsionTopRepι (AlgebraicClosure K) m` of the `m`-torsion points. -/
theorem range_kummerMap (hm : m ≠ 0) :
    (W.kummerMap hm).range = (LinearMap.ker ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      (ContinuousCohomology.map (.id _)
        (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1)).hom).toAddSubgroup := by
  have hS := W.kummer_contShortExact hm
  have h := (ContinuousCohomology.mapShortComplex₁_exact hS (i := 0) rfl).moduleCat_range_eq_ker
  ext c
  refine Iff.trans ?_ (SetLike.ext_iff.1 h c)
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨Q, hQ⟩ := W.exists_baseChange_eq ((ContinuousCohomology.zeroIso _).hom y)
    refine ⟨Q, ?_⟩
    have e : (⟨Affine.Point.baseChange K (AlgebraicClosure K) Q,
        (ContRepresentation.mem_invariants _).2
          fun σ => Affine.Point.map_baseChange (AlgEquiv.toAlgHom σ) Q⟩ :
        (W.kummerShortComplex m).X₃.ρ.invariants) =
        (ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₃).hom y := Subtype.ext hQ
    exact (congrArg (fun z => ContinuousCohomology.δ hS 0 1 rfl
      ((ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₃).inv z)) e).trans
      (congrArg _ (Iso.hom_inv_id_apply _ _))

end WeierstrassCurve
