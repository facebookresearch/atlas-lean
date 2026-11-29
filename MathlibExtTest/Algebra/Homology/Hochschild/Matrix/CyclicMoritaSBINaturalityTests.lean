/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.CyclicMoritaSBI
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Abel
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero polynomial matrix naturality and native SBI values

The classes are formed by actual native cycle projections before applying any
comparison. Over ZMod6, the polynomial endomorphism X ↦ 2X tests forward and inverse
Morita naturality at the raw matrix class E00·X. Native two-column inclusion and an
explicit degree-two cyclic cycle test the SBI presentation and its signs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open ModuleCat.Algebra.Hochschild.Matrix
open scoped TensorProduct BigOperators

namespace CyclicMoritaSBINaturalityTests

universe v w

private abbrev k := ZMod 6
private abbrev c := ComplexShape.down ℕ

private theorem cycle0 (K : ChainComplex (ModuleCat.{w} k) ℕ) (x : K.X 0) :
    (K.sc 0).g x = 0 := by
  change (K.d 0 (c.next 0)).hom x = 0
  rw [ChainComplex.next_nat_zero, K.shape 0 0 (by decide)]
  rfl

private def totalPoint
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) [K.HasTotal c]
    (x : (K.X 0).X 0) : (K.total c).X 0 :=
  (K.ιTotal c 0 0 0 rfl).hom x

private def totalClass
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) [K.HasTotal c]
    (x : (K.X 0).X 0) : (K.total c).homology 0 :=
  HomologicalComplex.moduleCatCycleClass (K.total c) 0 (totalPoint K x)
    (cycle0 (K.total c) (totalPoint K x))

private theorem totalIncoming_zero
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) [K.HasTotal c]
    (hv : (K.X 0).d 1 0 = 0) (hh : (K.d 1 0).f 0 = 0) :
    (K.total c).d 1 0 = 0 := by
  have hn : ¬ c.Rel 0 (c.next 0) := by
    rw [ChainComplex.next_nat_zero]
    decide
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  change p + q = 1 at h
  rw [comp_zero]
  change K.ιTotal c p q 1 h ≫ (K.D₁ c 1 0 + K.D₂ c 1 0) = 0
  rw [comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  have hc : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
  rcases hc with hc | hc
  · rcases hc with ⟨hp, hq⟩
    subst p
    subst q
    rw [K.d₁_eq_zero c 0 1 0 hn,
      K.d₂_eq c 0 (show c.Rel 1 0 from rfl) 0 rfl, hv,
      zero_comp, smul_zero, zero_add]
  · rcases hc with ⟨hp, hq⟩
    subst p
    subst q
    rw [K.d₁_eq c (show c.Rel 1 0 from rfl) 0 0 rfl, hh, zero_comp, smul_zero,
      K.d₂_eq_zero c 1 0 0 hn, add_zero]

private def zeroCell
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) {D : ModuleCat.{w} k}
    (f : (K.X 0).X 0 ⟶ D) (p q : ℕ) (h : p + q = 0) : (K.X p).X q ⟶ D := by
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst p
  subst q
  exact f

private def coefficient0
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) [K.HasTotal c]
    {D : ModuleCat.{w} k} (f : (K.X 0).X 0 ⟶ D) : (K.total c).X 0 ⟶ D :=
  K.totalDesc (zeroCell K f)

private theorem coefficient0_point
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) [K.HasTotal c]
    {D : ModuleCat.{w} k} (f : (K.X 0).X 0 ⟶ D) (x : (K.X 0).X 0) :
    (coefficient0 K f).hom (totalPoint K x) = f.hom x := by
  have hi : K.ιTotal c 0 0 0 rfl ≫ coefficient0 K f = f := by
    dsimp only [coefficient0]
    rw [HomologicalComplex₂.ι_totalDesc]
    rfl
  exact ConcreteCategory.congr_hom hi x

private def decode
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) [K.HasTotal c]
    (hz : (K.total c).d 1 0 = 0) {D : ModuleCat.{w} k}
    (f : (K.X 0).X 0 ⟶ D) : (K.total c).homology 0 ⟶ D :=
  ((K.total c).isoHomologyπ 1 0 rfl hz).inv ≫
    (K.total c).iCycles 0 ≫ coefficient0 K f

private theorem decode_totalClass
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) [K.HasTotal c]
    (hz : (K.total c).d 1 0 = 0) {D : ModuleCat.{w} k}
    (f : (K.X 0).X 0 ⟶ D) (x : (K.X 0).X 0) :
    (decode K hz f).hom (totalClass K x) = f.hom x := by
  let z : (K.total c).cycles 0 :=
    ((K.total c).sc 0).cyclesMk (totalPoint K x) (cycle0 _ _)
  have hp := ConcreteCategory.congr_hom
    ((K.total c).isoHomologyπ_hom_inv_id 1 0 rfl hz) z
  change (((K.total c).isoHomologyπ 1 0 rfl hz).inv).hom
    (((K.total c).homologyπ 0).hom z) = z at hp
  have hv := congrArg
    (fun t : (K.total c).cycles 0 =>
      (coefficient0 K f).hom (((K.total c).iCycles 0).hom t)) hp
  change (decode K hz f).hom (totalClass K x) =
    (coefficient0 K f).hom (((K.total c).iCycles 0).hom z) at hv
  have hi := HomologicalComplex.moduleCat_iCycles_cyclesMk
    (K.total c) 0 (totalPoint K x) (cycle0 _ _)
  exact hv.trans ((congrArg (coefficient0 K f).hom hi).trans (coefficient0_point K f x))

private theorem totalClass_map
    {K L : HomologicalComplex₂ (ModuleCat.{w} k) c c} [K.HasTotal c] [L.HasTotal c]
    (φ : K ⟶ L) (x : (K.X 0).X 0) :
    (HomologicalComplex.homologyMap (HomologicalComplex₂.total.map φ c) 0).hom
        (totalClass K x) = totalClass L (((φ.f 0).f 0).hom x) := by
  have hι : K.ιTotal c 0 0 0 rfl ≫ (HomologicalComplex₂.total.map φ c).f 0 =
      (φ.f 0).f 0 ≫ L.ιTotal c 0 0 0 rfl :=
    HomologicalComplex₂.ιTotal_map φ 0 0 0 rfl
  have hp : ((HomologicalComplex₂.total.map φ c).f 0).hom (totalPoint K x) =
      totalPoint L (((φ.f 0).f 0).hom x) := by
    exact ConcreteCategory.congr_hom hι x
  have hc := HomologicalComplex.moduleCatCycleClass_naturality
    (HomologicalComplex₂.total.map φ c) 0 (totalPoint K x) (cycle0 _ _)
  simpa only [totalClass, hp] using hc

private def emptyEval (B : Type v) [Ring B] [Algebra k B] :
    chainLevel k B B 0 →ₗ[k] B :=
  ((TensorProduct.congr (LinearEquiv.refl k B)
    (PiTensorProduct.isEmptyEquiv (R := k) (s := fun _ : Fin 0 => B) (Fin 0))).trans
      (TensorProduct.rid k B)).toLinearMap

private def word0 (B : Type v) [Ring B] [Algebra k B] (x : B) :
    chainLevel k B B 0 :=
  x ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i)

private theorem emptyEval_word0 (B : Type v) [Ring B] [Algebra k B] (x : B) :
    emptyEval B (word0 B x) = x := by
  simp [emptyEval, word0, PiTensorProduct.isEmptyEquiv_apply_tprod]

private def class0 (B : Type v) [Ring B] [Algebra k B] (x : B) :
    cyclicHomology k B 0 :=
  totalClass (cyclicBicomplex k B) (word0 B x)

private theorem cyclicMap_zero (B : Type v) [Ring B] [Algebra k B] :
    cyclicMap k B 0 = 𝟙 (chainLevel k B B 0) := by
  apply ModuleCat.hom_ext
  change TensorPower.consCyclicOperator k B 0 = 1
  exact TensorPower.consCyclicOperator_zero k B

private theorem scalar_b_zero (B : Type v) [CommRing B] [Algebra k B] :
    (bComplex k B).d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m t
  let F : TensorPower k 1 B →ₗ[k] chainLevel k B B 0 :=
    ((bComplex k B).d 1 0).hom.comp (TensorProduct.mk k B (TensorPower k 1 B) m)
  have hf : F = 0 := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro a
    change ((bComplex k B).d 1 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) = 0
    have hd := bComplex_d k B 0
    simp only [Fin.sum_univ_two, pow_zero, pow_one, one_zsmul, neg_one_zsmul] at hd
    have h := ConcreteCategory.congr_hom hd (m ⊗ₜ[k] PiTensorProduct.tprod k a)
    change ((bComplex k B).d 1 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      (regularFace k B 0 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) -
        (regularFace k B 0 (Fin.last 1)).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) at h
    rw [regularFace_first_tprod, regularFace_last_tprod] at h
    have ha : hochschildDropFirst a = hochschildDropLast a := by
      funext i
      exact Fin.elim0 i
    simpa only [ha, mul_comm m (a 0), sub_self] using h
  exact DFunLike.congr_fun hf t

private theorem scalar_edges_zero (B : Type v) [CommRing B] [Algebra k B] :
    ((cyclicBicomplex k B).X 0).d 1 0 = 0 ∧
      ((cyclicBicomplex k B).d 1 0).f 0 = 0 := by
  have he : Even (0 : ℕ) := ⟨0, rfl⟩
  constructor
  · rw [cyclicBicomplex_vertical]
    simp only [ite_eq_left he, scalar_b_zero B]
  · rw [cyclicBicomplex_horizontal]
    simp only [ite_eq_left he, cyclicMap_zero B, sub_self]

private theorem scalar_incoming_zero (B : Type v) [CommRing B] [Algebra k B] :
    (cyclicTotal k B).d 1 0 = 0 :=
  totalIncoming_zero (cyclicBicomplex k B) (scalar_edges_zero B).1 (scalar_edges_zero B).2

private def scalarDecode (B : Type v) [CommRing B] [Algebra k B] :
    cyclicHomology k B 0 ⟶ ModuleCat.of k B :=
  decode (cyclicBicomplex k B) (scalar_incoming_zero B) (ModuleCat.ofHom (emptyEval B))

private theorem scalarDecode_class (B : Type v) [CommRing B] [Algebra k B] (x : B) :
    (scalarDecode B).hom (class0 B x) = x :=
  (decode_totalClass (cyclicBicomplex k B) (scalar_incoming_zero B)
    (ModuleCat.ofHom (emptyEval B)) (word0 B x)).trans (emptyEval_word0 B x)

private theorem trace_word0 (B : Type v) [Ring B] [Algebra k B]
    (r : ℕ) (b : Fin r) (x : B) :
    generalizedTrace k (Fin r) 0
      (word0 (Matrix (Fin r) (Fin r) B) (Matrix.single b b x)) = word0 B x := by
  dsimp only [word0]
  rw [generalizedTrace_zero, Matrix.trace_single_eq_same]

private theorem trace_class0 (B : Type v) [Ring B] [Algebra k B]
    (r : ℕ) (b : Fin r) (x : B) :
    (cyclicHomologyTrace k B r 0).hom
      (class0 (Matrix (Fin r) (Fin r) B) (Matrix.single b b x)) = class0 B x := by
  have h := totalClass_map (cyclicBicomplexTrace k B r)
    (word0 (Matrix (Fin r) (Fin r) B) (Matrix.single b b x))
  rw [cyclicBicomplexTrace_f_f] at h
  change (cyclicHomologyTrace k B r 0).hom
    (class0 (Matrix (Fin r) (Fin r) B) (Matrix.single b b x)) =
      totalClass (cyclicBicomplex k B)
        (generalizedTrace k (Fin r) 0
          (word0 (Matrix (Fin r) (Fin r) B) (Matrix.single b b x))) at h
  rw [trace_word0] at h
  exact h

private abbrev P := Polynomial k
private abbrev M := Matrix (Fin 2) (Fin 2) P
private def doubleX : P →ₐ[k] P := Polynomial.aeval (2 * Polynomial.X : P)

private theorem doubleX_X : doubleX Polynomial.X = (2 : P) * Polynomial.X := by
  exact Polynomial.aeval_X _

private theorem word0_linearMap {B C : Type v} [Ring B] [Ring C]
    [Algebra k B] [Algebra k C] (f : B →ₗ[k] C) (x : B) :
    TensorPower.consLevelMap f 0 (word0 B x) = word0 C (f x) := by
  simp only [TensorPower.consLevelMap, word0, TensorProduct.map_tmul,
    PiTensorProduct.map_tprod]
  congr 1
  apply congrArg (PiTensorProduct.tprod k)
  funext i
  exact Fin.elim0 i

private theorem class0_map {B C : Type v} [Ring B] [Ring C]
    [Algebra k B] [Algebra k C] (f : B →ₙₐ[k] C) (x : B) :
    (cyclicHomologyMap f 0).hom (class0 B x) = class0 C (f x) := by
  have h := totalClass_map (cyclicBicomplexHom f) (word0 B x)
  rw [cyclicBicomplexHom_f_f] at h
  change (cyclicHomologyMap f 0).hom (class0 B x) =
    totalClass (cyclicBicomplex k C) (TensorPower.consLevelMap (f : B →ₗ[k] C) 0 (word0 B x)) at h
  rw [word0_linearMap] at h
  exact h

private def rawMatrixX : cyclicHomology k M 0 :=
  class0 M (Matrix.single 0 0 (Polynomial.X : P))
private def rawMatrix2X : cyclicHomology k M 0 :=
  class0 M (Matrix.single 0 0 ((2 : P) * Polynomial.X))

private theorem morita_class (x : P) :
    (cyclicMoritaIso k P 2 0 0).hom.hom (class0 M (Matrix.single 0 0 x)) = class0 P x := by
  simpa only [cyclicMoritaIso_hom] using trace_class0 P 2 0 x

private theorem morita_inverse_class (x : P) :
    (cyclicMoritaIso k P 2 0 0).inv.hom (class0 P x) =
      class0 M (Matrix.single 0 0 x) := by
  let e := cyclicMoritaIso k P 2 0 0
  have h := ConcreteCategory.congr_hom e.hom_inv_id (class0 M (Matrix.single 0 0 x))
  change e.inv.hom (e.hom.hom (class0 M (Matrix.single 0 0 x))) =
    class0 M (Matrix.single 0 0 x) at h
  rw [morita_class] at h
  exact h

private theorem matrix_doubleX_class :
    (cyclicHomologyMap (doubleX.mapMatrix (m := Fin 2)).toNonUnitalAlgHom 0).hom rawMatrixX =
      rawMatrix2X := by
  rw [rawMatrixX, class0_map]
  change class0 M ((doubleX.mapMatrix (m := Fin 2)) (Matrix.single 0 0 Polynomial.X)) = _
  have h : (doubleX.mapMatrix (m := Fin 2)) (Matrix.single 0 0 Polynomial.X) =
      Matrix.single 0 0 ((2 : P) * Polynomial.X) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp only [doubleX_X, map_zero]
  rw [h]
  rfl

private theorem forward_square :
    (cyclicMoritaIso k P 2 0 0).hom.hom
        ((cyclicHomologyMap (doubleX.mapMatrix (m := Fin 2)).toNonUnitalAlgHom 0).hom
          rawMatrixX) =
      (cyclicHomologyMap doubleX.toNonUnitalAlgHom 0).hom
        ((cyclicMoritaIso k P 2 0 0).hom.hom rawMatrixX) :=
  ConcreteCategory.congr_hom (cyclicMoritaIso_naturality k P doubleX 2 0 0) rawMatrixX

private theorem inverse_square :
    (cyclicHomologyMap (doubleX.mapMatrix (m := Fin 2)).toNonUnitalAlgHom 0).hom
        ((cyclicMoritaIso k P 2 0 0).inv.hom (class0 P Polynomial.X)) =
      (cyclicMoritaIso k P 2 0 0).inv.hom
        ((cyclicHomologyMap doubleX.toNonUnitalAlgHom 0).hom (class0 P Polynomial.X)) :=
  ConcreteCategory.congr_hom (cyclicMoritaIso_inv_naturality k P doubleX 2 0 0)
    (class0 P Polynomial.X)

example : (scalarDecode P).hom ((cyclicMoritaIso k P 2 0 0).hom.hom rawMatrixX) =
    (Polynomial.X : P) := by
  rw [rawMatrixX, morita_class, scalarDecode_class]

example : (scalarDecode P).hom
    ((cyclicMoritaIso k P 2 0 0).hom.hom
      ((cyclicHomologyMap (doubleX.mapMatrix (m := Fin 2)).toNonUnitalAlgHom 0).hom
        rawMatrixX)) = (2 : P) * Polynomial.X := by
  rw [matrix_doubleX_class, rawMatrix2X, morita_class, scalarDecode_class]

example : ((scalarDecode P).hom
    ((cyclicHomologyMap doubleX.toNonUnitalAlgHom 0).hom
      ((cyclicMoritaIso k P 2 0 0).hom.hom rawMatrixX))).coeff 1 = (2 : k) := by
  rw [← forward_square, matrix_doubleX_class, rawMatrix2X, morita_class, scalarDecode_class]
  simp

example : (cyclicMoritaIso k P 2 0 0).inv.hom (class0 P ((2 : P) * Polynomial.X)) =
    rawMatrix2X := by
  exact morita_inverse_class _

example : (cyclicHomologyMap (doubleX.mapMatrix (m := Fin 2)).toNonUnitalAlgHom 0).hom
    ((cyclicMoritaIso k P 2 0 0).inv.hom (class0 P Polynomial.X)) = rawMatrix2X := by
  rw [inverse_square, class0_map, doubleX_X]
  exact morita_inverse_class _

example : rawMatrix2X ≠ 0 := by
  intro h
  have hv := congrArg
    (fun z => ((scalarDecode P).hom ((cyclicMoritaIso k P 2 0 0).hom.hom z)).coeff 1) h
  rw [rawMatrix2X, morita_class, scalarDecode_class, map_zero, map_zero] at hv
  have h2 : (2 : k) = 0 := by simpa using hv
  exact (by decide : (2 : k) ≠ 0) h2

example : (scalarDecode P).hom
    ((cyclicMoritaIso k P 2 0 0).hom.hom
      ((cyclicMoritaIso k P 2 0 0).inv.hom (class0 P ((2 : P) * Polynomial.X)))) =
    (2 : P) * Polynomial.X := by
  rw [morita_inverse_class, morita_class, scalarDecode_class]

private def firstTwoPoint (B : Type v) [Ring B] [Algebra k B] (x : B) :
    (cyclicFirstTwoColumns k B).X 0 :=
  (cyclicFirstTwoColumnCell k B (0 : Fin 2) 0 0 rfl).hom (word0 B x)

private def firstTwoClass (B : Type v) [Ring B] [Algebra k B] (x : B) :
    cyclicRawHochschildHomology k B 0 :=
  HomologicalComplex.moduleCatCycleClass (cyclicFirstTwoColumns k B) 0 (firstTwoPoint B x)
    (cycle0 _ _)

private theorem inclusion_firstTwoClass (B : Type v) [Ring B] [Algebra k B] (x : B) :
    (cyclicSBIInclusion k B 0).hom (firstTwoClass B x) = class0 B x := by
  rw [cyclicSBIInclusion_eq_homologyMap]
  have hp : (cyclicTwoColumnSequence k B).f.f 0 (firstTwoPoint B x) =
      totalPoint (cyclicBicomplex k B) (word0 B x) :=
    ConcreteCategory.congr_hom (cyclicFirstTwoColumnCell_inclusion k B (0 : Fin 2) 0 0 rfl)
      (word0 B x)
  have h := HomologicalComplex.moduleCatCycleClass_naturality
    (cyclicTwoColumnSequence k B).f 0 (firstTwoPoint B x) (cycle0 _ _)
  simpa only [firstTwoClass, class0, totalClass, hp] using h

private theorem ordinaryMorita_firstTwoClass (x : P) :
    (cyclicFirstTwoMoritaIso k P 2 0 0).hom.hom
        (firstTwoClass M (Matrix.single 0 0 x)) = firstTwoClass P x := by
  letI := cyclicSBIInclusion_isIso_zero k P
  apply (ModuleCat.mono_iff_injective (cyclicSBIInclusion k P 0)).mp inferInstance
  have h := ConcreteCategory.congr_hom (cyclicMoritaIso_SBI_I k P 2 0 0)
    (firstTwoClass M (Matrix.single 0 0 x))
  change (cyclicSBIInclusion k P 0).hom
      ((cyclicFirstTwoMoritaIso k P 2 0 0).hom.hom
        (firstTwoClass M (Matrix.single 0 0 x))) =
    (cyclicMoritaIso k P 2 0 0).hom.hom
      ((cyclicSBIInclusion k M 0).hom (firstTwoClass M (Matrix.single 0 0 x))) at h
  rw [inclusion_firstTwoClass, morita_class] at h
  exact h.trans (inclusion_firstTwoClass P x).symm

example : (cyclicSBIInclusion k P 0).hom (firstTwoClass P (5 : P)) = class0 P (5 : P) :=
  inclusion_firstTwoClass P 5

example : (cyclicFirstTwoMoritaIso k P 2 0 0).hom.hom
    (firstTwoClass M (Matrix.single 0 0 (Polynomial.X : P))) = firstTwoClass P Polynomial.X :=
  ordinaryMorita_firstTwoClass Polynomial.X

example : ((scalarDecode P).hom
    ((cyclicSBIInclusion k P 0).hom
      ((cyclicFirstTwoMoritaIso k P 2 0 0).hom.hom
        (firstTwoClass M (Matrix.single 0 0 ((2 : P) * Polynomial.X)))))).coeff 1 =
      (2 : k) := by
  rw [ordinaryMorita_firstTwoClass, inclusion_firstTwoClass, scalarDecode_class]
  simp

private abbrev scalarBicomplex := cyclicBicomplex k k
private abbrev scalarTotal := cyclicTotal k k

private def scalarUnitWord (n : ℕ) : chainLevel k k k n :=
  (1 : k) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin n => (1 : k))

private lemma scalar_unit_word_zero : scalarUnitWord 0 = word0 k 1 := by
  apply congrArg (fun t => (1 : k) ⊗ₜ[k] PiTensorProduct.tprod k t)
  funext i
  exact Fin.elim0 i

private lemma scalar_b_two_unit :
    ((bComplex k k).d 2 1).hom (scalarUnitWord 2) = scalarUnitWord 1 := by
  have h := complex_d_two_tprod
    (l := NonUnitalAlgHom.lmul k k) (r := regularRight (k := k) (A := k))
    (h := fun a b m => regular_commute (k := k) (A := k) a (MulOpposite.unop b) m)
    (1 : k) (fun _ : Fin 2 => (1 : k))
  rw [regularRight_apply] at h
  change ((bComplex k k).d 2 1).hom (scalarUnitWord 2) =
    ((1 : k) * 1) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : k)) -
      (1 : k) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : k) * 1) +
        ((1 : k) * 1) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : k)) at h
  simpa only [mul_one, scalarUnitWord, sub_self, zero_add] using h

private lemma scalar_bprime_one_unit :
    ((bPrimeComplex k k).d 1 0).hom (scalarUnitWord 1) = scalarUnitWord 0 := by
  have h := bPrimeComplex_d_one_tprod k k (1 : k) (fun _ : Fin 1 => (1 : k))
  simpa only [scalarUnitWord, mul_one] using h

private lemma scalar_cyclic_one_unit :
    (cyclicMap k k 1).hom (scalarUnitWord 1) = -scalarUnitWord 1 := by
  have h := TensorPower.consCyclicOperator_tmul k k 1 (fun _ : Fin 2 => (1 : k))
  change (cyclicMap k k 1).hom (scalarUnitWord 1) =
    (-1 : k) ^ 1 • scalarUnitWord 1 at h
  simpa only [pow_one, neg_one_smul] using h

private lemma scalar_norm_zero : normMap k k 0 = 𝟙 (chainLevel k k k 0) := by
  rw [normMap_sum_power, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, cyclicPowerMap_zero]

private lemma scalar_horizontal_piece (p q : ℕ) (h : p + q = 1) :
    scalarBicomplex.d₁ c (p + 1) q 1 =
      ((scalarBicomplex.d (p + 1) p).f q) ≫ scalarBicomplex.ιTotal c p q 1 h := by
  rw [scalarBicomplex.d₁_eq c (show c.Rel (p + 1) p from rfl) q 1 h]
  change (1 : ℤˣ) •
    (((scalarBicomplex.d (p + 1) p).f q) ≫ scalarBicomplex.ιTotal c p q 1 h) = _
  exact one_smul _ _

private lemma scalar_vertical_piece (p q : ℕ) (h : p + q = 1) :
    scalarBicomplex.d₂ c p (q + 1) 1 =
      signedVertical k k p q ≫ scalarBicomplex.ιTotal c p q 1 h := by
  rw [scalarBicomplex.d₂_eq c p (show c.Rel (q + 1) q from rfl) 1 h]
  change (c.ε p) •
    (((scalarBicomplex.X p).d (q + 1) q) ≫ scalarBicomplex.ιTotal c p q 1 h) =
      ((c.ε p) • ((scalarBicomplex.X p).d (q + 1) q)) ≫
        scalarBicomplex.ιTotal c p q 1 h
  symm
  apply Linear.units_smul_comp

private lemma scalar_cell02_d :
    scalarBicomplex.ιTotal c 0 2 2 rfl ≫ scalarTotal.d 2 1 =
      (bComplex k k).d 2 1 ≫ scalarBicomplex.ιTotal c 0 1 1 rfl := by
  have hn : ¬ c.Rel 0 (c.next 0) := by rw [ChainComplex.next_nat_zero]; decide
  change scalarBicomplex.ιTotal c 0 2 2 rfl ≫
    (scalarBicomplex.D₁ c 2 1 + scalarBicomplex.D₂ c 2 1) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    scalarBicomplex.d₁_eq_zero c 0 2 1 hn, scalar_vertical_piece 0 1 rfl,
    signedVertical_eq, if_pos (show Even (0 : ℕ) from ⟨0, rfl⟩), zero_add]

private lemma scalar_cell11_d :
    scalarBicomplex.ιTotal c 1 1 2 rfl ≫ scalarTotal.d 2 1 =
      (𝟙 (chainLevel k k k 1) - cyclicMap k k 1) ≫
          scalarBicomplex.ιTotal c 0 1 1 rfl -
        (bPrimeComplex k k).d 1 0 ≫ scalarBicomplex.ιTotal c 1 0 1 rfl := by
  change scalarBicomplex.ιTotal c 1 1 2 rfl ≫
    (scalarBicomplex.D₁ c 2 1 + scalarBicomplex.D₂ c 2 1) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    scalar_horizontal_piece 0 1 rfl, scalar_vertical_piece 1 0 rfl,
    cyclicBicomplex_horizontal, if_pos (show Even (0 : ℕ) from ⟨0, rfl⟩),
    signedVertical_eq, if_neg (by decide : ¬ Even (1 : ℕ))]
  simp only [Preadditive.neg_comp, sub_eq_add_neg]

private lemma scalar_cell20_d :
    scalarBicomplex.ιTotal c 2 0 2 rfl ≫ scalarTotal.d 2 1 =
      normMap k k 0 ≫ scalarBicomplex.ιTotal c 1 0 1 rfl := by
  have hn : ¬ c.Rel 0 (c.next 0) := by rw [ChainComplex.next_nat_zero]; decide
  change scalarBicomplex.ιTotal c 2 0 2 rfl ≫
    (scalarBicomplex.D₁ c 2 1 + scalarBicomplex.D₂ c 2 1) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    scalar_horizontal_piece 1 0 rfl, cyclicBicomplex_horizontal,
    if_neg (by decide : ¬ Even (1 : ℕ)), scalarBicomplex.d₂_eq_zero c 2 0 1 hn,
    add_zero]

private def scalarCellPoint (p q : ℕ) (h : p + q = 2) : scalarTotal.X 2 :=
  (scalarBicomplex.ιTotal c p q 2 h).hom (scalarUnitWord q)

private def scalarRowPoint : scalarTotal.X 1 :=
  (scalarBicomplex.ιTotal c 0 1 1 rfl).hom (scalarUnitWord 1)

private def scalarColumnPoint : scalarTotal.X 1 :=
  (scalarBicomplex.ιTotal c 1 0 1 rfl).hom (scalarUnitWord 0)

private lemma scalar_cell02_value :
    (scalarTotal.d 2 1).hom (scalarCellPoint 0 2 rfl) = scalarRowPoint := by
  have h := ConcreteCategory.congr_hom scalar_cell02_d (scalarUnitWord 2)
  change (scalarTotal.d 2 1).hom (scalarCellPoint 0 2 rfl) =
    (scalarBicomplex.ιTotal c 0 1 1 rfl).hom
      (((bComplex k k).d 2 1).hom (scalarUnitWord 2)) at h
  exact h.trans (congrArg (scalarBicomplex.ιTotal c 0 1 1 rfl).hom scalar_b_two_unit)

private lemma scalar_cell11_value :
    (scalarTotal.d 2 1).hom (scalarCellPoint 1 1 rfl) =
      scalarRowPoint + scalarRowPoint - scalarColumnPoint := by
  have h := ConcreteCategory.congr_hom scalar_cell11_d (scalarUnitWord 1)
  change (scalarTotal.d 2 1).hom (scalarCellPoint 1 1 rfl) =
    (scalarBicomplex.ιTotal c 0 1 1 rfl).hom
      (scalarUnitWord 1 - (cyclicMap k k 1).hom (scalarUnitWord 1)) -
      (scalarBicomplex.ιTotal c 1 0 1 rfl).hom
        (((bPrimeComplex k k).d 1 0).hom (scalarUnitWord 1)) at h
  rw [scalar_cyclic_one_unit, scalar_bprime_one_unit, map_sub, map_neg] at h
  simpa only [scalarRowPoint, scalarColumnPoint, sub_neg_eq_add] using h

private lemma scalar_cell20_value :
    (scalarTotal.d 2 1).hom (scalarCellPoint 2 0 rfl) = scalarColumnPoint := by
  have h := ConcreteCategory.congr_hom scalar_cell20_d (scalarUnitWord 0)
  rw [scalar_norm_zero] at h
  exact h

/- The three coefficients are (-2,1,1). The stored additive expression avoids conflating
integer module actions with a different scalar dictionary; all three inputs are unit words. -/
private def scalarUnitCyclePoint : scalarTotal.X 2 :=
  -(scalarCellPoint 0 2 rfl + scalarCellPoint 0 2 rfl) +
    scalarCellPoint 1 1 rfl + scalarCellPoint 2 0 rfl

private lemma scalar_unit_cycle : (scalarTotal.d 2 1).hom scalarUnitCyclePoint = 0 := by
  rw [scalarUnitCyclePoint, map_add, map_add, map_neg, map_add,
    scalar_cell02_value, scalar_cell11_value, scalar_cell20_value]
  abel

private def scalarFiveCyclePoint : scalarTotal.X 2 := (5 : k) • scalarUnitCyclePoint

private lemma scalar_five_cycle : (scalarTotal.sc 2).g scalarFiveCyclePoint = 0 := by
  change (scalarTotal.d 2 (c.next 2)).hom scalarFiveCyclePoint = 0
  rw [show c.next 2 = 1 from ChainComplex.next_nat_succ 1]
  exact ((scalarTotal.d 2 1).hom.map_smul (5 : k) scalarUnitCyclePoint).trans
    (by rw [scalar_unit_cycle, smul_zero])

private def scalarFiveClass : cyclicHomology k k 2 :=
  HomologicalComplex.moduleCatCycleClass scalarTotal 2 scalarFiveCyclePoint scalar_five_cycle

private abbrev scalarOuterEmbedding := _root_.partialTotalOuterEmbedding 2
private abbrev scalarTail := cyclicTwoColumnTail k k
private abbrev scalarTailBicomplex := scalarBicomplex.restriction scalarOuterEmbedding
private abbrev scalarTailTotal := scalarTailBicomplex.total c

private def scalarTailCoordinate : scalarTail.X 2 ⟶ scalarTotal.X 0 :=
  (cyclicTwoColumnTailNatIso k k).hom.f 2 ≫
    (scalarTotal.extendXIso scalarOuterEmbedding (rfl : 0 + 2 = 2)).hom

private lemma scalar_surviving_tail_cell :
    scalarBicomplex.ιTotal c 2 0 2 rfl ≫ (cyclicTwoColumnSequence k k).g.f 2 ≫
      scalarTailCoordinate = scalarBicomplex.ιTotal c 0 0 0 rfl := by
  let a := HomologicalComplex₂.partialTotalCokernelTailIso scalarBicomplex 1
  let b := HomologicalComplex₂.evenOuterExtensionTotalIso scalarTailBicomplex 1
  let f := HomologicalComplex₂.total.map (cyclicOuterTailTwoIso k k).hom c
  let eR := scalarTailTotal.extendXIso scalarOuterEmbedding (rfl : 0 + 2 = 2)
  let eT := scalarTotal.extendXIso scalarOuterEmbedding (rfl : 0 + 2 = 2)
  let eB := scalarTailBicomplex.extendXIso scalarOuterEmbedding (rfl : 0 + 2 = 2)
  let D := scalarTailBicomplex.extend scalarOuterEmbedding
  have hπ : (cyclicTwoColumnSequence k k).g.f 2 ≫ a.hom.f 2 =
      (HomologicalComplex₂.total.map
        (HomologicalComplex.natTailProjection scalarBicomplex 2) c).f 2 := by
    have h := congrArg (fun g => g.f 2)
      (HomologicalComplex₂.partialTotalCokernelTailIso_π scalarBicomplex 1)
    simpa only [HomologicalComplex.comp_f] using h
  have hMap : scalarBicomplex.ιTotal c 2 0 2 rfl ≫
      (HomologicalComplex₂.total.map
        (HomologicalComplex.natTailProjection scalarBicomplex 2) c).f 2 =
      ((HomologicalComplex.natTailProjection scalarBicomplex 2).f 2).f 0 ≫
        D.ιTotal c 2 0 2 rfl := by
    rw [HomologicalComplex₂.ιTotal_map]
  have hTailPoint : ((HomologicalComplex.natTailProjection scalarBicomplex 2).f 2).f 0 =
      eB.inv.f 0 := by
    rw [HomologicalComplex.natTailProjection_f scalarBicomplex 2 0 2 rfl,
      HomologicalComplex.comp_f]
    change (𝟙 (chainLevel k k k 0)) ≫ eB.inv.f 0 = eB.inv.f 0
    exact Category.id_comp _
  have hEven : b.hom.f 2 ≫ eR.hom =
      (HomologicalComplex₂.outerExtensionTotalXIso scalarTailBicomplex
        2 2 0 rfl).hom := by
    change (HomologicalComplex₂.outerExtensionTotalDegreeIso scalarTailBicomplex 2 2).hom ≫
      eR.hom = _
    rw [HomologicalComplex₂.outerExtensionTotalDegreeIso, if_pos (by decide)]
    change ((HomologicalComplex₂.outerExtensionTotalXIso scalarTailBicomplex
      2 2 0 rfl).hom ≫ eR.inv) ≫ eR.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hCell : eB.inv.f 0 ≫ D.ιTotal c 2 0 2 rfl ≫ b.hom.f 2 ≫ eR.hom =
      scalarTailBicomplex.ιTotal c 0 0 0 rfl := by
    calc
      _ = eB.inv.f 0 ≫ D.ιTotal c 2 0 2 rfl ≫
          (HomologicalComplex₂.outerExtensionTotalXIso scalarTailBicomplex
            2 2 0 rfl).hom := by rw [hEven]
      _ = scalarTailBicomplex.ιTotal c 0 0 0 rfl :=
        HomologicalComplex₂.outerExtensionTotalXIso_hom_ι scalarTailBicomplex
          2 2 0 0 0 rfl rfl
  have hExtend : (HomologicalComplex.extendMap f scalarOuterEmbedding).f 2 ≫ eT.hom =
      eR.hom ≫ f.f 0 := by
    rw [HomologicalComplex.extendMap_f f scalarOuterEmbedding rfl]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hOriginal : scalarTailBicomplex.ιTotal c 0 0 0 rfl ≫ f.f 0 =
      scalarBicomplex.ιTotal c 0 0 0 rfl := by
    rw [HomologicalComplex₂.ιTotal_map, cyclicOuterTailTwoIso_hom_f_f, Category.id_comp]
  change scalarBicomplex.ιTotal c 2 0 2 rfl ≫ (cyclicTwoColumnSequence k k).g.f 2 ≫
      (a.hom.f 2 ≫ b.hom.f 2 ≫
        (HomologicalComplex.extendMap f scalarOuterEmbedding).f 2) ≫ eT.hom = _
  calc
    _ = scalarBicomplex.ιTotal c 2 0 2 rfl ≫
        ((cyclicTwoColumnSequence k k).g.f 2 ≫ a.hom.f 2) ≫ b.hom.f 2 ≫
          ((HomologicalComplex.extendMap f scalarOuterEmbedding).f 2 ≫ eT.hom) := by
      simp only [Category.assoc]
    _ = scalarBicomplex.ιTotal c 2 0 2 rfl ≫
        (HomologicalComplex₂.total.map
          (HomologicalComplex.natTailProjection scalarBicomplex 2) c).f 2 ≫
            b.hom.f 2 ≫ eR.hom ≫ f.f 0 := by rw [hπ, hExtend]
    _ = (((HomologicalComplex.natTailProjection scalarBicomplex 2).f 2).f 0 ≫
        D.ιTotal c 2 0 2 rfl ≫ b.hom.f 2 ≫ eR.hom) ≫ f.f 0 := by
      simpa only [Category.assoc] using
        congrArg (fun g => g ≫ b.hom.f 2 ≫ eR.hom ≫ f.f 0) hMap
    _ = scalarTailBicomplex.ιTotal c 0 0 0 rfl ≫ f.f 0 := by rw [hTailPoint, hCell]
    _ = scalarBicomplex.ιTotal c 0 0 0 rfl := hOriginal

private def scalarIntegerTailCoordinate : scalarTail.X 2 ⟶ scalarTotal.X 0 :=
  (scalarTail.extendXIso (ComplexShape.embeddingDownNatToIntShift 0) rfl).inv ≫
    (cyclicTwoColumnTailIso k k).hom.f (2 : ℤ) ≫
      (HomologicalComplex.extendDownNatToIntShiftXIso scalarTotal 2 0).hom

private lemma scalar_integer_tail_coordinate : scalarIntegerTailCoordinate =
    scalarTailCoordinate := by
  let e₀ := ComplexShape.embeddingDownNatToIntShift 0
  let e₂ := ComplexShape.embeddingDownNatToIntShift 2
  let Q := scalarTail
  let T := scalarTotal
  let a := cyclicTwoColumnTailNatIso k k
  let qX := Q.extendXIso e₀ (rfl : e₀.f 2 = 2)
  let nX := (T.extend scalarOuterEmbedding).extendXIso e₀
    (rfl : e₀.f 2 = 2)
  let tN := T.extendXIso scalarOuterEmbedding (rfl : 0 + 2 = 2)
  let tZ := T.extendXIso e₂ (rfl : e₂.f 0 = 2)
  change qX.inv ≫ (HomologicalComplex.extendMap a.hom e₀).f 2 ≫
      (HomologicalComplex.extendNatAddIntIso T 2).hom.f 2 ≫ tZ.hom = a.hom.f 2 ≫ tN.hom
  rw [HomologicalComplex.extendMap_f a.hom e₀ rfl,
    HomologicalComplex.extendNatAddIntIso_hom_f T 2 0]
  change qX.inv ≫ qX.hom ≫ a.hom.f 2 ≫ nX.inv ≫
      (nX.hom ≫ tN.hom) ≫ tZ.inv ≫ tZ.hom = a.hom.f 2 ≫ tN.hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private lemma scalar_unit_tail_value :
    scalarTailCoordinate.hom
      (((cyclicTwoColumnSequence k k).g.f 2).hom scalarUnitCyclePoint) =
      totalPoint scalarBicomplex (word0 k 1) := by
  have h02 := ConcreteCategory.congr_hom
    (cyclicTwoColumnProjection_retained k k (0 : Fin 2) 2 2 rfl) (scalarUnitWord 2)
  have h11 := ConcreteCategory.congr_hom
    (cyclicTwoColumnProjection_retained k k (1 : Fin 2) 1 2 rfl) (scalarUnitWord 1)
  change ((cyclicTwoColumnSequence k k).g.f 2).hom (scalarCellPoint 0 2 rfl) = 0 at h02
  change ((cyclicTwoColumnSequence k k).g.f 2).hom (scalarCellPoint 1 1 rfl) = 0 at h11
  have h20 := ConcreteCategory.congr_hom scalar_surviving_tail_cell (scalarUnitWord 0)
  change scalarTailCoordinate.hom
    (((cyclicTwoColumnSequence k k).g.f 2).hom (scalarCellPoint 2 0 rfl)) =
      totalPoint scalarBicomplex (scalarUnitWord 0) at h20
  rw [scalarUnitCyclePoint, map_add, map_add, map_neg, map_add, h02, h11,
    add_zero, neg_zero, zero_add, zero_add]
  exact h20.trans (congrArg (totalPoint scalarBicomplex) scalar_unit_word_zero)

private lemma scalar_word_five : word0 k (5 : k) = (5 : k) • word0 k (1 : k) := by
  simp only [word0, ← TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma scalar_five_tail_value :
    scalarTailCoordinate.hom
      (((cyclicTwoColumnSequence k k).g.f 2).hom scalarFiveCyclePoint) =
      totalPoint scalarBicomplex (word0 k (5 : k)) := by
  rw [scalarFiveCyclePoint, map_smul, map_smul, scalar_unit_tail_value, scalar_word_five]
  exact ((scalarBicomplex.ιTotal c 0 0 0 rfl).hom.map_smul (5 : k) (word0 k 1)).symm

private lemma scalar_tail_cycle_coordinate :
    HomologicalComplex.cyclesMap (cyclicTwoColumnSequence k k).g 2 ≫
        (cyclicConnesSBIPresentation k k).tailCyclesComparison 0 ≫ scalarTotal.iCycles 0 =
      scalarTotal.iCycles 2 ≫ (cyclicTwoColumnSequence k k).g.f 2 ≫ scalarTailCoordinate := by
  let D := cyclicConnesSBIPresentation k k
  have h : D.tailCyclesComparison 0 ≫ scalarTotal.iCycles 0 =
      scalarTail.iCycles 2 ≫ scalarIntegerTailCoordinate := by
    have h := D.tailCyclesComparison_iCycles 0
    change D.tailCyclesComparison 0 ≫ scalarTotal.iCycles 0 =
      scalarTail.iCycles 2 ≫
        (scalarTail.extendXIso (ComplexShape.embeddingDownNatToIntShift 0) rfl).inv ≫
          (cyclicTwoColumnTailIso k k).hom.f (2 : ℤ) ≫
            (𝟙 ((scalarTotal.extend (ComplexShape.embeddingDownNatToIntShift 2)).X 2)) ≫
              (HomologicalComplex.extendDownNatToIntShiftXIso scalarTotal 2 0).hom at h
    simpa only [Category.id_comp] using h
  calc
    _ = HomologicalComplex.cyclesMap (cyclicTwoColumnSequence k k).g 2 ≫
        (D.tailCyclesComparison 0 ≫ scalarTotal.iCycles 0) := by simp only [Category.assoc]
    _ = HomologicalComplex.cyclesMap (cyclicTwoColumnSequence k k).g 2 ≫
        scalarTail.iCycles 2 ≫ scalarIntegerTailCoordinate := by rw [h]
    _ = (HomologicalComplex.cyclesMap (cyclicTwoColumnSequence k k).g 2 ≫
        scalarTail.iCycles 2) ≫ scalarIntegerTailCoordinate := by simp only [Category.assoc]
    _ = (scalarTotal.iCycles 2 ≫ (cyclicTwoColumnSequence k k).g.f 2) ≫
        scalarIntegerTailCoordinate := by rw [HomologicalComplex.cyclesMap_i]
    _ = scalarTotal.iCycles 2 ≫ (cyclicTwoColumnSequence k k).g.f 2 ≫
        scalarTailCoordinate := by rw [scalar_integer_tail_coordinate]; simp only [Category.assoc]

private lemma scalar_periodicity_class :
    (cyclicSBIPeriodicity k k 0).hom scalarFiveClass = class0 k (5 : k) := by
  let z₂ : scalarTotal.cycles 2 :=
    (scalarTotal.sc 2).cyclesMk scalarFiveCyclePoint scalar_five_cycle
  let z₀ : scalarTotal.cycles 0 :=
    (scalarTotal.sc 0).cyclesMk (totalPoint scalarBicomplex (word0 k (5 : k))) (cycle0 _ _)
  have hCycle : ((cyclicConnesSBIPresentation k k).tailCyclesComparison 0).hom
      ((HomologicalComplex.cyclesMap (cyclicTwoColumnSequence k k).g 2).hom z₂) = z₀ := by
    apply (ModuleCat.mono_iff_injective (scalarTotal.iCycles 0)).mp inferInstance
    have h := ConcreteCategory.congr_hom scalar_tail_cycle_coordinate z₂
    change (scalarTotal.iCycles 0).hom
      (((cyclicConnesSBIPresentation k k).tailCyclesComparison 0).hom
        ((HomologicalComplex.cyclesMap (cyclicTwoColumnSequence k k).g 2).hom z₂)) =
      scalarTailCoordinate.hom (((cyclicTwoColumnSequence k k).g.f 2).hom
        ((scalarTotal.iCycles 2).hom z₂)) at h
    have h₂ := HomologicalComplex.moduleCat_iCycles_cyclesMk
      scalarTotal 2 scalarFiveCyclePoint scalar_five_cycle
    have h₀ := HomologicalComplex.moduleCat_iCycles_cyclesMk scalarTotal 0
      (totalPoint scalarBicomplex (word0 k (5 : k))) (cycle0 _ _)
    rw [show (scalarTotal.iCycles 2).hom z₂ = scalarFiveCyclePoint from h₂] at h
    exact h.trans (scalar_five_tail_value.trans h₀.symm)
  have hS : scalarTotal.homologyπ 2 ≫ cyclicSBIPeriodicity k k 0 =
      HomologicalComplex.cyclesMap (cyclicTwoColumnSequence k k).g 2 ≫
        (cyclicConnesSBIPresentation k k).tailCyclesComparison 0 ≫ scalarTotal.homologyπ 0 := by
    change scalarTotal.homologyπ 2 ≫
      (HomologicalComplex.homologyMap (cyclicTwoColumnSequence k k).g 2 ≫
        ((cyclicConnesSBIPresentation k k).tailHomologyIso 0).hom) = _
    rw [HomologicalComplex.homologyπ_naturality_assoc,
      CategoryTheory.ConnesSBIPresentation.homologyπ_tailHomologyIso_hom]
  have h := ConcreteCategory.congr_hom hS z₂
  change (cyclicSBIPeriodicity k k 0).hom scalarFiveClass =
    (scalarTotal.homologyπ 0).hom
      (((cyclicConnesSBIPresentation k k).tailCyclesComparison 0).hom
        ((HomologicalComplex.cyclesMap (cyclicTwoColumnSequence k k).g 2).hom z₂)) at h
  rw [hCycle] at h
  exact h

example : (scalarTotal.sc 2).g scalarFiveCyclePoint = 0 := scalar_five_cycle

example : (cyclicSBIPeriodicity k k 0).hom scalarFiveClass = class0 k (5 : k) :=
  scalar_periodicity_class

example : (scalarDecode k).hom ((cyclicSBIPeriodicity k k 0).hom scalarFiveClass) = (5 : k) := by
  rw [scalar_periodicity_class]
  exact scalarDecode_class k (5 : k)

example : (cyclicSBIPeriodicity k k 0).hom scalarFiveClass ≠ 0 := by
  intro h
  have hv := scalarDecode_class k (5 : k)
  rw [← scalar_periodicity_class, h, map_zero] at hv
  norm_num [k] at hv

example : (scalarDecode k).hom ((cyclicSBIPeriodicity k k 0).hom (-scalarFiveClass)) =
    (1 : k) := by
  rw [map_neg, map_neg, scalar_periodicity_class, scalarDecode_class]
  norm_num [k]

end CyclicMoritaSBINaturalityTests
