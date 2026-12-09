/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.CyclicMorita
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero cyclic matrix classes and trace coordinates

Over k = ℤ/6, the degree-zero cell containing 5E00 defines a cyclic homology class.
The scalar incoming differential is zero: its two contributions are the commutator
boundary and 1 minus the degree-zero cyclic operator. The resulting scalar homology
detector reads 5 from generalized trace. Top-left padding from size 2 to size 3 preserves
this coordinate. A lifted algebra in Type 1 and an additional carrier height 2 exercise
the actual lifted total trace on independently projected classes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open ModuleCat.Algebra.Hochschild.Matrix
open scoped TensorProduct BigOperators

namespace CyclicMoritaValueTests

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

private def matrixClass : cyclicHomology k (Matrix (Fin 2) (Fin 2) k) 0 :=
  class0 (Matrix (Fin 2) (Fin 2) k) (Matrix.single 0 0 (5 : k))

private theorem matrix_trace_value :
    (scalarDecode k).hom ((cyclicHomologyTrace k k 2 0).hom matrixClass) = 5 := by
  dsimp only [matrixClass]
  rw [trace_class0]
  exact scalarDecode_class k 5

private theorem matrixClass_ne_zero : matrixClass ≠ 0 := by
  intro h
  have hv := congrArg
    (fun z => (scalarDecode k).hom ((cyclicHomologyTrace k k 2 0).hom z)) h
  rw [matrix_trace_value, map_zero, map_zero] at hv
  exact (by decide : (5 : k) ≠ 0) hv

private abbrev pad := Matrix.zeroExtendAlgHom (k := k) (A := k)
  (show 2 ≤ 3 from by decide)

private def paddedClass : cyclicHomology k (Matrix (Fin 3) (Fin 3) k) 0 :=
  (cyclicHomologyMap pad 0).hom matrixClass

private theorem padded_trace_class :
    (cyclicHomologyTrace k k 3 0).hom paddedClass = class0 k 5 := by
  have hp := ConcreteCategory.congr_hom
    (cyclicHomology_zeroExtend_trace k k (show 2 ≤ 3 from by decide) 0) matrixClass
  change (cyclicHomologyTrace k k 3 0).hom paddedClass =
    (cyclicHomologyTrace k k 2 0).hom matrixClass at hp
  exact hp.trans (trace_class0 k 2 0 5)

private theorem padded_trace_value :
    (scalarDecode k).hom ((cyclicHomologyTrace k k 3 0).hom paddedClass) = 5 :=
  (congrArg (scalarDecode k).hom padded_trace_class).trans (scalarDecode_class k 5)

-- The matrix class comes from its raw degree-zero cell; scalar detection precedes comparison.
example : (scalarDecode k).hom (class0 k 5) = (5 : k) := scalarDecode_class k 5

example : (cyclicMoritaIso k k 2 0 0).hom.hom matrixClass = class0 k 5 := by
  rw [cyclicMoritaIso_hom]
  exact trace_class0 k 2 0 5

example : (scalarDecode k).hom ((cyclicMoritaIso k k 2 0 0).hom.hom matrixClass) =
    (5 : k) := by
  rw [cyclicMoritaIso_hom]
  exact matrix_trace_value

example : matrixClass ≠ 0 := matrixClass_ne_zero

-- This is the actual nonunital top-left 2-to-3 map on cyclic homology.
example : (cyclicZeroExtendHomologyIso k k (show 2 ≤ 3 from by decide) 0 0).hom.hom
    matrixClass = paddedClass := by
  rw [cyclicZeroExtendHomologyIso_hom]
  rfl

example : (scalarDecode k).hom ((cyclicMoritaIso k k 3 0 0).hom.hom paddedClass) =
    (5 : k) := by
  rw [cyclicMoritaIso_hom]
  exact padded_trace_value

example : paddedClass ≠ 0 := by
  intro h
  have hv := congrArg
    (fun z => (scalarDecode k).hom ((cyclicHomologyTrace k k 3 0).hom z)) h
  rw [padded_trace_value, map_zero, map_zero] at hv
  exact (by decide : (5 : k) ≠ 0) hv

-- The algebra already lives in Type 1; the coefficient cells are then lifted to height 2.
private abbrev B := ULift.{1} k
private abbrev U := ModuleCat.uliftFunctor.{2, 1} k
private abbrev liftS : HomologicalComplex₂ (ModuleCat.{2} k) c c :=
  ((U.mapHomologicalComplex c).mapHomologicalComplex c).obj
    (cyclicBicomplex k (Matrix (Fin 2) (Fin 2) B))
private abbrev liftT : HomologicalComplex₂ (ModuleCat.{2} k) c c :=
  ((U.mapHomologicalComplex c).mapHomologicalComplex c).obj (cyclicBicomplex k B)
private abbrev liftTrace : liftS.total c ⟶ liftT.total c :=
  cyclicTotalTraceAtHeight.{0, 1, 2} k B 2

private def liftedMatrixClass : (liftS.total c).homology 0 :=
  totalClass liftS
    (ULift.up (word0 (Matrix (Fin 2) (Fin 2) B) (Matrix.single 0 0 (ULift.up (5 : k)))))

private def liftedScalarClass : (liftT.total c).homology 0 :=
  totalClass liftT (ULift.up (word0 B (ULift.up (5 : k))))

private theorem lifted_incoming_zero : (liftT.total c).d 1 0 = 0 := by
  apply totalIncoming_zero liftT
  · change U.map (((cyclicBicomplex k B).X 0).d 1 0) = 0
    rw [(scalar_edges_zero B).1]
    exact U.map_zero
  · change U.map (((cyclicBicomplex k B).d 1 0).f 0) = 0
    rw [(scalar_edges_zero B).2]
    exact U.map_zero

private def liftedDecode : (liftT.total c).homology 0 ⟶ U.obj (ModuleCat.of k B) :=
  decode liftT lifted_incoming_zero (U.map (ModuleCat.ofHom (emptyEval B)))

private theorem lifted_decode_value :
    liftedDecode.hom liftedScalarClass = ULift.up (ULift.up (5 : k)) := by
  have hd := decode_totalClass liftT lifted_incoming_zero
    (U.map (ModuleCat.ofHom (emptyEval B))) (ULift.up (word0 B (ULift.up (5 : k))))
  change liftedDecode.hom liftedScalarClass =
    ULift.up (emptyEval B (word0 B (ULift.up (5 : k)))) at hd
  exact hd.trans (congrArg (fun x : B => (ULift.up x : U.obj (ModuleCat.of k B)))
    (emptyEval_word0 B (ULift.up (5 : k))))

private theorem lifted_trace_class :
    (HomologicalComplex.homologyMap liftTrace 0).hom liftedMatrixClass =
      liftedScalarClass := by
  have h := totalClass_map (cyclicBicomplexTraceAtHeight.{0, 1, 2} k B 2)
    (ULift.up (word0 (Matrix (Fin 2) (Fin 2) B) (Matrix.single 0 0 (ULift.up (5 : k)))))
  rw [cyclicBicomplexTraceAtHeight_f_f_up, trace_word0] at h
  exact h

example : (cyclicMoritaIso k B 2 0 0).hom.hom
    (class0 (Matrix (Fin 2) (Fin 2) B) (Matrix.single 0 0 (ULift.up (5 : k)))) =
      class0 B (ULift.up (5 : k)) := by
  rw [cyclicMoritaIso_hom]
  exact trace_class0 B 2 0 (ULift.up (5 : k))

example : QuasiIso liftTrace :=
  cyclicTotalTraceAtHeight_quasiIso.{0, 1, 2} k B 2 0

example : (HomologicalComplex.homologyMap liftTrace 0).hom liftedMatrixClass =
    liftedScalarClass := lifted_trace_class

example : (liftedDecode.hom
    ((HomologicalComplex.homologyMap liftTrace 0).hom liftedMatrixClass)).down.down =
      (5 : k) := by
  rw [lifted_trace_class, lifted_decode_value]

example : liftedMatrixClass ≠ 0 := by
  intro h
  have hv := congrArg
    (fun z => liftedDecode.hom ((HomologicalComplex.homologyMap liftTrace 0).hom z)) h
  rw [lifted_trace_class, lifted_decode_value, map_zero, map_zero] at hv
  have hd := congrArg (fun x : U.obj (ModuleCat.of k B) => x.down.down) hv
  exact (by decide : (5 : k) ≠ 0) hd

end CyclicMoritaValueTests
