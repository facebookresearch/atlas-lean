/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ConnesSBI.ExactFunctorCoherence
public import MathlibExt.Algebra.Homology.SBISequence.ReindexCoherence
public import MathlibExt.Algebra.Homology.Hochschild.Matrix.StableCyclicSBI
public import MathlibExt.Algebra.Homology.Hochschild.Matrix.Corner
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.IsConnected
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.Abel
public meta import Mathlib.Tactic.FinCases

/-!
# Exact-functor composition and final reindexing on actual SBI classes

The coefficient base is the integers and the polynomial algebra is a Type-one
lift of ZMod6[X]. Raw tensor cells form the degree-zero polynomial class and
coefficient5 degree-two cycle with weights(-2,1,1). The ordinary connecting
coordinate is earned from the native short-exact boundary, with value1 for X
and value5 for its negative; periodicity has value5.

A nonconstant Fin2 diagram has the actual nonunital Mat2 to Mat3 zero extension.
The final Fin1 selector and successive native ULift functors from height2 to
height3 to height4 act on classes formed before all tested comparisons.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open ModuleCat.Algebra.Hochschild.Matrix
open scoped TensorProduct BigOperators

namespace ExactFunctorReindexValueTests
namespace Scalar

universe v w

private abbrev k := ℤ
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

private abbrev liftedBicomplex (B : Type v) [Ring B] [Algebra k B] :
    HomologicalComplex₂ (ModuleCat.{max v 2} k) c c :=
  (((ModuleCat.uliftFunctor.{2, v} k).mapHomologicalComplex c).mapHomologicalComplex c).obj
    (cyclicBicomplex k B)

private def liftedClass0 (B : Type v) [Ring B] [Algebra k B] (x : B) :
    (StableCyclicMorita.cyclicComplexAt.{0, v, 2} k B).homology 0 :=
  totalClass (liftedBicomplex B) (ULift.up (word0 B x))

private theorem lifted_scalar_incoming_zero (B : Type v) [CommRing B] [Algebra k B] :
    ((liftedBicomplex B).total c).d 1 0 = 0 := by
  let L := ModuleCat.uliftFunctor.{2, v} k
  have hv : ((liftedBicomplex B).X 0).d 1 0 = 0 := by
    change L.map (((cyclicBicomplex k B).X 0).d 1 0) = 0
    rw [(scalar_edges_zero B).1]
    exact L.map_zero _ _
  have hh : ((liftedBicomplex B).d 1 0).f 0 = 0 := by
    change L.map (((cyclicBicomplex k B).d 1 0).f 0) = 0
    rw [(scalar_edges_zero B).2]
    exact L.map_zero _ _
  exact totalIncoming_zero (liftedBicomplex B) hv hh

private def liftedEmptyEval (B : Type v) [Ring B] [Algebra k B] :
    ((liftedBicomplex B).X 0).X 0 ⟶
      (ModuleCat.uliftFunctor.{2, v} k).obj (ModuleCat.of k B) :=
  (ModuleCat.uliftFunctor.{2, v} k).map (ModuleCat.ofHom (emptyEval B))

private def liftedScalarDecode (B : Type v) [CommRing B] [Algebra k B] :
    (StableCyclicMorita.cyclicComplexAt.{0, v, 2} k B).homology 0 ⟶
      (ModuleCat.uliftFunctor.{2, v} k).obj (ModuleCat.of k B) :=
  decode (liftedBicomplex B) (lifted_scalar_incoming_zero B) (liftedEmptyEval B)

private theorem lifted_scalar_decode_class (B : Type v) [CommRing B] [Algebra k B] (x : B) :
    (liftedScalarDecode B).hom (liftedClass0 B x) = ULift.up x := by
  have h := decode_totalClass (liftedBicomplex B) (lifted_scalar_incoming_zero B)
    (liftedEmptyEval B) (ULift.up (word0 B x))
  change (liftedScalarDecode B).hom (liftedClass0 B x) =
    ULift.up (emptyEval B (word0 B x)) at h
  exact h.trans (congrArg ULift.up (emptyEval_word0 B x))


private abbrev P₀ := Polynomial (ZMod 6)
private abbrev P := ULift.{1} P₀
private abbrev L := ModuleCat.uliftFunctor.{2, 1} k
private abbrev K := cyclicBicomplexAtHeight.{0, 1, 2} k P
private abbrev D := cyclicConnesSBIPresentationAtHeight.{0, 1, 2} k P
private abbrev T := K.total c
private abbrev O := K.partialTotal 1
private abbrev Q := cokernel (K.partialTotalι 1)

private def X : P := ULift.up Polynomial.X
private def five : P := ULift.up 5

private def coefficient (n : ℕ) : P →ₗ[k] ZMod 6 :=
  ((Polynomial.lcoeff (ZMod 6) n).restrictScalars k).comp ULift.moduleEquiv.toLinearMap

private def word1 (a b : P) : chainLevel k P P 1 :=
  a ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => b)

private def derivativeWord : chainLevel k P P 1 →ₗ[k] ZMod 6 :=
  (LinearMap.mul' k (ZMod 6)).comp
    (TensorProduct.map (coefficient 0)
      ((coefficient 1).comp
        (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => P) 0).toLinearMap))

private theorem derivative_word (a b : P) :
    derivativeWord (word1 a b) = a.down.coeff 0 * b.down.coeff 1 := by
  simp [derivativeWord, word1, coefficient, TensorProduct.map_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

private def cellPoint (p q n : ℕ) (h : p + q = n)
    (x : chainLevel k P P q) : T.X n :=
  (K.ιTotal c p q n h).hom (ULift.up x)

private def retainedPoint (p : Fin 2) (q n : ℕ) (h : p.val + q = n)
    (x : chainLevel k P P q) : O.X n :=
  (K.partialTotalComponent 1 p q n h).hom (ULift.up x)

private def polynomialClass : T.homology 0 := liftedClass0 P X
private def fiveClass : T.homology 0 := liftedClass0 P five


private def unitWord (n : ℕ) : chainLevel k P P n :=
  (1 : P) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin n => (1 : P))

private theorem unit_word_zero : unitWord 0 = word0 P 1 := by
  apply congrArg (fun a : Fin 0 → P => (1 : P) ⊗ₜ[k] PiTensorProduct.tprod k a)
  funext i
  exact Fin.elim0 i

private theorem b_two_unit : ((bComplex k P).d 2 1).hom (unitWord 2) = unitWord 1 := by
  have h := complex_d_two_tprod
    (l := NonUnitalAlgHom.lmul k P) (r := regularRight (k := k) (A := P))
    (h := fun a b m => regular_commute (k := k) (A := P) a (MulOpposite.unop b) m)
    (1 : P) (fun _ : Fin 2 => (1 : P))
  rw [regularRight_apply] at h
  change ((bComplex k P).d 2 1).hom (unitWord 2) =
    ((1 : P) * 1) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : P)) -
      (1 : P) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : P) * 1) +
        ((1 : P) * 1) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : P)) at h
  simpa only [mul_one, unitWord, sub_self, zero_add] using h

private theorem bprime_one_unit :
    ((bPrimeComplex k P).d 1 0).hom (unitWord 1) = unitWord 0 := by
  have h := bPrimeComplex_d_one_tprod k P (1 : P) (fun _ : Fin 1 => (1 : P))
  simpa only [unitWord, mul_one] using h

private theorem cyclic_one_unit : (cyclicMap k P 1).hom (unitWord 1) = -unitWord 1 := by
  have h := TensorPower.consCyclicOperator_tmul k P 1 (fun _ : Fin 2 => (1 : P))
  change (cyclicMap k P 1).hom (unitWord 1) = (-1 : k) ^ 1 • unitWord 1 at h
  simpa only [pow_one, neg_one_smul] using h

private theorem norm_zero : normMap k P 0 = 𝟙 (chainLevel k P P 0) := by
  rw [normMap_sum_power, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, cyclicPowerMap_zero]

private theorem horizontal_piece (p q n : ℕ) (h : p + q = n) :
    K.d₁ c (p + 1) q n = (K.d (p + 1) p).f q ≫ K.ιTotal c p q n h := by
  rw [K.d₁_eq c (show c.Rel (p + 1) p from rfl) q n h]
  change (1 : ℤˣ) • ((K.d (p + 1) p).f q ≫ K.ιTotal c p q n h) = _
  exact one_smul _ _

private theorem vertical_piece (p q n : ℕ) (h : p + q = n) :
    K.d₂ c p (q + 1) n = L.map (signedVertical k P p q) ≫ K.ιTotal c p q n h := by
  rw [K.d₂_eq c p (show c.Rel (q + 1) q from rfl) n h]
  change (c.ε p) • (L.map (((cyclicBicomplex k P).X p).d (q + 1) q) ≫
      K.ιTotal c p q n h) =
    L.map ((c.ε p) • ((cyclicBicomplex k P).X p).d (q + 1) q) ≫ K.ιTotal c p q n h
  simp only [Units.smul_def, Functor.map_zsmul, Preadditive.zsmul_comp]

private theorem horizontal_zero_column (q : ℕ) :
    (K.d 1 0).f q = L.map (𝟙 (chainLevel k P P q) - cyclicMap k P q) := by
  change L.map (((cyclicBicomplex k P).d 1 0).f q) = _
  rw [cyclicBicomplex_horizontal]
  rfl

private theorem horizontal_one_column (q : ℕ) :
    (K.d 2 1).f q = L.map (normMap k P q) := by
  change L.map (((cyclicBicomplex k P).d 2 1).f q) = _
  rw [cyclicBicomplex_horizontal]
  simp only [if_neg (by decide : ¬ Even (1 : ℕ))]

private theorem cell02_d : K.ιTotal c 0 2 2 rfl ≫ T.d 2 1 =
    L.map ((bComplex k P).d 2 1) ≫ K.ιTotal c 0 1 1 rfl := by
  have hn : ¬ c.Rel 0 (c.next 0) := by rw [ChainComplex.next_nat_zero]; decide
  change K.ιTotal c 0 2 2 rfl ≫ (K.D₁ c 2 1 + K.D₂ c 2 1) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    K.d₁_eq_zero c 0 2 1 hn, vertical_piece 0 1 1 rfl,
    signedVertical_eq, if_pos (show Even (0 : ℕ) from ⟨0, rfl⟩), zero_add]

private theorem cell11_d : K.ιTotal c 1 1 2 rfl ≫ T.d 2 1 =
    L.map (𝟙 (chainLevel k P P 1) - cyclicMap k P 1) ≫ K.ιTotal c 0 1 1 rfl -
      L.map ((bPrimeComplex k P).d 1 0) ≫ K.ιTotal c 1 0 1 rfl := by
  change K.ιTotal c 1 1 2 rfl ≫ (K.D₁ c 2 1 + K.D₂ c 2 1) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    horizontal_piece 0 1 1 rfl, vertical_piece 1 0 1 rfl, horizontal_zero_column,
    signedVertical_eq, if_neg (by decide : ¬ Even (1 : ℕ)), L.map_neg]
  simp only [Preadditive.neg_comp, sub_eq_add_neg]

private theorem cell20_d : K.ιTotal c 2 0 2 rfl ≫ T.d 2 1 =
    L.map (normMap k P 0) ≫ K.ιTotal c 1 0 1 rfl := by
  have hn : ¬ c.Rel 0 (c.next 0) := by rw [ChainComplex.next_nat_zero]; decide
  change K.ιTotal c 2 0 2 rfl ≫ (K.D₁ c 2 1 + K.D₂ c 2 1) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    horizontal_piece 1 0 1 rfl, horizontal_one_column, K.d₂_eq_zero c 2 0 1 hn, add_zero]

private def rowPoint : T.X 1 := cellPoint 0 1 1 rfl (unitWord 1)
private def columnPoint : T.X 1 := cellPoint 1 0 1 rfl (unitWord 0)

private theorem cell02_value : (T.d 2 1).hom (cellPoint 0 2 2 rfl (unitWord 2)) =
    rowPoint := by
  have h := ConcreteCategory.congr_hom cell02_d (ULift.up (unitWord 2))
  change (T.d 2 1).hom (cellPoint 0 2 2 rfl (unitWord 2)) =
    (K.ιTotal c 0 1 1 rfl).hom (ULift.up (((bComplex k P).d 2 1).hom (unitWord 2))) at h
  exact h.trans (congrArg (K.ιTotal c 0 1 1 rfl).hom (congrArg ULift.up b_two_unit))

private theorem cell11_value : (T.d 2 1).hom (cellPoint 1 1 2 rfl (unitWord 1)) =
    rowPoint + rowPoint - columnPoint := by
  have h := ConcreteCategory.congr_hom cell11_d (ULift.up (unitWord 1))
  change (T.d 2 1).hom (cellPoint 1 1 2 rfl (unitWord 1)) =
    (K.ιTotal c 0 1 1 rfl).hom (ULift.up (unitWord 1 -
      (cyclicMap k P 1).hom (unitWord 1))) -
    (K.ιTotal c 1 0 1 rfl).hom
      (ULift.up (((bPrimeComplex k P).d 1 0).hom (unitWord 1))) at h
  rw [cyclic_one_unit, bprime_one_unit] at h
  have hup : (ULift.up (unitWord 1 + unitWord 1) : (K.X 0).X 1) =
      ULift.up (unitWord 1) + ULift.up (unitWord 1) := rfl
  simpa only [sub_neg_eq_add, hup, map_add, rowPoint, columnPoint, cellPoint] using h

private theorem cell20_value : (T.d 2 1).hom (cellPoint 2 0 2 rfl (unitWord 0)) =
    columnPoint := by
  have h := ConcreteCategory.congr_hom cell20_d (ULift.up (unitWord 0))
  rw [norm_zero, L.map_id] at h
  exact h

private def unitCyclePoint : T.X 2 :=
  -(cellPoint 0 2 2 rfl (unitWord 2) + cellPoint 0 2 2 rfl (unitWord 2)) +
    cellPoint 1 1 2 rfl (unitWord 1) + cellPoint 2 0 2 rfl (unitWord 0)

private theorem unit_cycle : (T.d 2 1).hom unitCyclePoint = 0 := by
  rw [unitCyclePoint, map_add, map_add, map_neg, map_add,
    cell02_value, cell11_value, cell20_value]
  abel

private def fiveCyclePoint : T.X 2 := (5 : k) • unitCyclePoint

private theorem five_cycle : (T.sc 2).g fiveCyclePoint = 0 := by
  change (T.d 2 (c.next 2)).hom fiveCyclePoint = 0
  rw [show c.next 2 = 1 from ChainComplex.next_nat_succ 1]
  exact ((T.d 2 1).hom.map_smul (5 : k) unitCyclePoint).trans
    (by rw [unit_cycle, smul_zero])

private def fiveCycleClass : T.homology 2 :=
  moduleCatCycleClass T 2 fiveCyclePoint five_cycle


private abbrev outerEmbedding := _root_.partialTotalOuterEmbedding 2
private abbrev tailBicomplex := K.restriction outerEmbedding
private abbrev tailTotal := tailBicomplex.total c

private def tailCoordinate : Q.X 2 ⟶ T.X 0 :=
  (cyclicTwoColumnTailNatIsoAtHeight.{0, 1, 2} k P).hom.f 2 ≫
    (T.extendXIso outerEmbedding (rfl : 0 + 2 = 2)).hom

private lemma surviving_tail_cell :
    K.ιTotal c 2 0 2 rfl ≫ (cokernel.π (K.partialTotalι 1)).f 2 ≫
      tailCoordinate = K.ιTotal c 0 0 0 rfl := by
  let a := HomologicalComplex₂.partialTotalCokernelTailIso K 1
  let b := HomologicalComplex₂.evenOuterExtensionTotalIso tailBicomplex 1
  let f := HomologicalComplex₂.total.map (cyclicOuterTailTwoIsoAtHeight.{0, 1, 2} k P).hom c
  let eR := tailTotal.extendXIso outerEmbedding (rfl : 0 + 2 = 2)
  let eT := T.extendXIso outerEmbedding (rfl : 0 + 2 = 2)
  let eB := tailBicomplex.extendXIso outerEmbedding (rfl : 0 + 2 = 2)
  let D := tailBicomplex.extend outerEmbedding
  have hπ : (cokernel.π (K.partialTotalι 1)).f 2 ≫ a.hom.f 2 =
      (HomologicalComplex₂.total.map
        (HomologicalComplex.natTailProjection K 2) c).f 2 := by
    have h := congrArg (fun g => g.f 2)
      (HomologicalComplex₂.partialTotalCokernelTailIso_π K 1)
    simpa only [HomologicalComplex.comp_f] using h
  have hMap : K.ιTotal c 2 0 2 rfl ≫
      (HomologicalComplex₂.total.map
        (HomologicalComplex.natTailProjection K 2) c).f 2 =
      ((HomologicalComplex.natTailProjection K 2).f 2).f 0 ≫
        D.ιTotal c 2 0 2 rfl := by
    rw [HomologicalComplex₂.ιTotal_map]
  have hTailPoint : ((HomologicalComplex.natTailProjection K 2).f 2).f 0 =
      eB.inv.f 0 := by
    rw [HomologicalComplex.natTailProjection_f K 2 0 2 rfl,
      HomologicalComplex.comp_f]
    change (𝟙 ((K.X 2).X 0)) ≫ eB.inv.f 0 = eB.inv.f 0
    exact Category.id_comp _
  have hEven : b.hom.f 2 ≫ eR.hom =
      (HomologicalComplex₂.outerExtensionTotalXIso tailBicomplex
        2 2 0 rfl).hom := by
    change (HomologicalComplex₂.outerExtensionTotalDegreeIso tailBicomplex 2 2).hom ≫
      eR.hom = _
    rw [HomologicalComplex₂.outerExtensionTotalDegreeIso, if_pos (by decide)]
    change ((HomologicalComplex₂.outerExtensionTotalXIso tailBicomplex
      2 2 0 rfl).hom ≫ eR.inv) ≫ eR.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hCell : eB.inv.f 0 ≫ D.ιTotal c 2 0 2 rfl ≫ b.hom.f 2 ≫ eR.hom =
      tailBicomplex.ιTotal c 0 0 0 rfl := by
    calc
      _ = eB.inv.f 0 ≫ D.ιTotal c 2 0 2 rfl ≫
          (HomologicalComplex₂.outerExtensionTotalXIso tailBicomplex
            2 2 0 rfl).hom := by rw [hEven]
      _ = tailBicomplex.ιTotal c 0 0 0 rfl :=
        HomologicalComplex₂.outerExtensionTotalXIso_hom_ι tailBicomplex
          2 2 0 0 0 rfl rfl
  have hExtend : (HomologicalComplex.extendMap f outerEmbedding).f 2 ≫ eT.hom =
      eR.hom ≫ f.f 0 := by
    rw [HomologicalComplex.extendMap_f f outerEmbedding rfl]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hOriginal : tailBicomplex.ιTotal c 0 0 0 rfl ≫ f.f 0 =
      K.ιTotal c 0 0 0 rfl := by
    rw [HomologicalComplex₂.ιTotal_map, cyclic_outer_tail_iso_at_height_hom_f_f, Category.id_comp]
  change K.ιTotal c 2 0 2 rfl ≫ (cokernel.π (K.partialTotalι 1)).f 2 ≫
      (a.hom.f 2 ≫ b.hom.f 2 ≫
        (HomologicalComplex.extendMap f outerEmbedding).f 2) ≫ eT.hom = _
  calc
    _ = K.ιTotal c 2 0 2 rfl ≫
        ((cokernel.π (K.partialTotalι 1)).f 2 ≫ a.hom.f 2) ≫ b.hom.f 2 ≫
          ((HomologicalComplex.extendMap f outerEmbedding).f 2 ≫ eT.hom) := by
      simp only [Category.assoc]
    _ = K.ιTotal c 2 0 2 rfl ≫
        (HomologicalComplex₂.total.map
          (HomologicalComplex.natTailProjection K 2) c).f 2 ≫
            b.hom.f 2 ≫ eR.hom ≫ f.f 0 := by rw [hπ, hExtend]
    _ = (((HomologicalComplex.natTailProjection K 2).f 2).f 0 ≫
        D.ιTotal c 2 0 2 rfl ≫ b.hom.f 2 ≫ eR.hom) ≫ f.f 0 := by
      simpa only [Category.assoc] using
        congrArg (fun g => g ≫ b.hom.f 2 ≫ eR.hom ≫ f.f 0) hMap
    _ = tailBicomplex.ιTotal c 0 0 0 rfl ≫ f.f 0 := by rw [hTailPoint, hCell]
    _ = K.ιTotal c 0 0 0 rfl := hOriginal

private def integerTailCoordinate : Q.X 2 ⟶ T.X 0 :=
  (Q.extendXIso (ComplexShape.embeddingDownNatToIntShift 0) rfl).inv ≫
    (cyclicTwoColumnTailIsoAtHeight.{0, 1, 2} k P).hom.f (2 : ℤ) ≫
      (HomologicalComplex.extendDownNatToIntShiftXIso T 2 0).hom

private lemma integer_tail_coordinate : integerTailCoordinate =
    tailCoordinate := by
  let e₀ := ComplexShape.embeddingDownNatToIntShift 0
  let e₂ := ComplexShape.embeddingDownNatToIntShift 2
  let Q := Q
  let T := T
  let a := cyclicTwoColumnTailNatIsoAtHeight.{0, 1, 2} k P
  let qX := Q.extendXIso e₀ (rfl : e₀.f 2 = 2)
  let nX := (T.extend outerEmbedding).extendXIso e₀
    (rfl : e₀.f 2 = 2)
  let tN := T.extendXIso outerEmbedding (rfl : 0 + 2 = 2)
  let tZ := T.extendXIso e₂ (rfl : e₂.f 0 = 2)
  change qX.inv ≫ (HomologicalComplex.extendMap a.hom e₀).f 2 ≫
      (HomologicalComplex.extendNatAddIntIso T 2).hom.f 2 ≫ tZ.hom = a.hom.f 2 ≫ tN.hom
  rw [HomologicalComplex.extendMap_f a.hom e₀ rfl,
    HomologicalComplex.extendNatAddIntIso_hom_f T 2 0]
  change qX.inv ≫ qX.hom ≫ a.hom.f 2 ≫ nX.inv ≫
      (nX.hom ≫ tN.hom) ≫ tZ.inv ≫ tZ.hom = a.hom.f 2 ≫ tN.hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem unit_tail_value :
    tailCoordinate.hom (((cokernel.π (K.partialTotalι 1)).f 2).hom unitCyclePoint) =
      cellPoint 0 0 0 rfl (word0 P 1) := by
  have h02 := ConcreteCategory.congr_hom
    (K.ιTotal_cokernel_partialTotalι_π_eq_zero 1 0 2 2 (by decide) rfl)
      (ULift.up (unitWord 2))
  have h11 := ConcreteCategory.congr_hom
    (K.ιTotal_cokernel_partialTotalι_π_eq_zero 1 1 1 2 (by decide) rfl)
      (ULift.up (unitWord 1))
  change ((cokernel.π (K.partialTotalι 1)).f 2).hom
    (cellPoint 0 2 2 rfl (unitWord 2)) = 0 at h02
  change ((cokernel.π (K.partialTotalι 1)).f 2).hom
    (cellPoint 1 1 2 rfl (unitWord 1)) = 0 at h11
  have h20 := ConcreteCategory.congr_hom surviving_tail_cell (ULift.up (unitWord 0))
  change tailCoordinate.hom (((cokernel.π (K.partialTotalι 1)).f 2).hom
    (cellPoint 2 0 2 rfl (unitWord 0))) = cellPoint 0 0 0 rfl (unitWord 0) at h20
  rw [unitCyclePoint, map_add, map_add, map_neg, map_add, h02, h11,
    add_zero, neg_zero, zero_add, zero_add]
  exact h20.trans (congrArg (cellPoint 0 0 0 rfl) unit_word_zero)

private theorem word0_five : word0 P five = (5 : k) • word0 P 1 := by
  have h : (5 : k) • (1 : P) = five := by
    apply ULift.ext
    change (5 : k) • (1 : P₀) = (5 : P₀)
    simp only [zsmul_eq_mul, Int.cast_ofNat, mul_one]
  rw [word0, word0, ← TensorProduct.smul_tmul', h]

private theorem five_tail_value :
    tailCoordinate.hom (((cokernel.π (K.partialTotalι 1)).f 2).hom fiveCyclePoint) =
      cellPoint 0 0 0 rfl (word0 P five) := by
  rw [fiveCyclePoint, map_smul, map_smul, unit_tail_value, word0_five]
  exact ((K.ιTotal c 0 0 0 rfl).hom.map_smul (5 : k)
    (ULift.up (word0 P 1))).symm

private theorem tail_cycle_coordinate :
    HomologicalComplex.cyclesMap (cokernel.π (K.partialTotalι 1)) 2 ≫
        D.tailCyclesComparison 0 ≫ T.iCycles 0 =
      T.iCycles 2 ≫ (cokernel.π (K.partialTotalι 1)).f 2 ≫ tailCoordinate := by
  have h : D.tailCyclesComparison 0 ≫ T.iCycles 0 = Q.iCycles 2 ≫
      integerTailCoordinate := by
    have h := D.tailCyclesComparison_iCycles 0
    change D.tailCyclesComparison 0 ≫ T.iCycles 0 = Q.iCycles 2 ≫
      (Q.extendXIso (ComplexShape.embeddingDownNatToIntShift 0) rfl).inv ≫
        (cyclicTwoColumnTailIsoAtHeight.{0, 1, 2} k P).hom.f (2 : ℤ) ≫
          (𝟙 ((T.extend (ComplexShape.embeddingDownNatToIntShift 2)).X 2)) ≫
            (HomologicalComplex.extendDownNatToIntShiftXIso T 2 0).hom at h
    simpa only [Category.id_comp] using h
  calc
    _ = HomologicalComplex.cyclesMap (cokernel.π (K.partialTotalι 1)) 2 ≫
        (D.tailCyclesComparison 0 ≫ T.iCycles 0) := Category.assoc _ _ _
    _ = HomologicalComplex.cyclesMap (cokernel.π (K.partialTotalι 1)) 2 ≫
        (Q.iCycles 2 ≫ integerTailCoordinate) :=
      congrArg (fun q : Q.cycles 2 ⟶ T.X 0 =>
        HomologicalComplex.cyclesMap (cokernel.π (K.partialTotalι 1)) 2 ≫ q) h
    _ = (HomologicalComplex.cyclesMap (cokernel.π (K.partialTotalι 1)) 2 ≫ Q.iCycles 2) ≫
        integerTailCoordinate := (Category.assoc _ _ _).symm
    _ = (T.iCycles 2 ≫ (cokernel.π (K.partialTotalι 1)).f 2) ≫ integerTailCoordinate := by
      rw [HomologicalComplex.cyclesMap_i]
    _ = _ := by rw [integer_tail_coordinate]; exact Category.assoc _ _ _

private theorem periodicity_five_class : D.S 0 fiveCycleClass = fiveClass := by
  let z₂ : T.cycles 2 := (T.sc 2).cyclesMk fiveCyclePoint five_cycle
  let z₀ : T.cycles 0 := (T.sc 0).cyclesMk
    (cellPoint 0 0 0 rfl (word0 P five)) (cycle0 _ _)
  have hCycle : D.tailCyclesComparison 0
      (HomologicalComplex.cyclesMap (cokernel.π (K.partialTotalι 1)) 2 z₂) = z₀ := by
    apply (ModuleCat.mono_iff_injective (T.iCycles 0)).mp inferInstance
    have h := ConcreteCategory.congr_hom tail_cycle_coordinate z₂
    have h₂ := moduleCat_iCycles_cyclesMk T 2 fiveCyclePoint five_cycle
    have h₀ := moduleCat_iCycles_cyclesMk T 0
      (cellPoint 0 0 0 rfl (word0 P five)) (cycle0 _ _)
    change (T.iCycles 0).hom
      (D.tailCyclesComparison 0 (HomologicalComplex.cyclesMap
        (cokernel.π (K.partialTotalι 1)) 2 z₂)) =
      tailCoordinate.hom (((cokernel.π (K.partialTotalι 1)).f 2).hom
        ((T.iCycles 2).hom z₂)) at h
    rw [show (T.iCycles 2).hom z₂ = fiveCyclePoint from h₂] at h
    exact h.trans (five_tail_value.trans h₀.symm)
  have hS : T.homologyπ 2 ≫ D.S 0 =
      HomologicalComplex.cyclesMap (cokernel.π (K.partialTotalι 1)) 2 ≫
        D.tailCyclesComparison 0 ≫ T.homologyπ 0 := by
    change T.homologyπ 2 ≫ (HomologicalComplex.homologyMap
      (cokernel.π (K.partialTotalι 1)) 2 ≫ (D.tailHomologyIso 0).hom) = _
    rw [HomologicalComplex.homologyπ_naturality_assoc,
      CategoryTheory.ConnesSBIPresentation.homologyπ_tailHomologyIso_hom]
  have h := ConcreteCategory.congr_hom hS z₂
  change D.S 0 fiveCycleClass = T.homologyπ 0
    (D.tailCyclesComparison 0 (HomologicalComplex.cyclesMap
      (cokernel.π (K.partialTotalι 1)) 2 z₂)) at h
  rw [hCycle] at h
  exact h

private def derivative0 : chainLevel k P P 0 →ₗ[k] ZMod 6 :=
  (coefficient 1).comp (emptyEval P)

private theorem derivative0_word (x : P) : derivative0 (word0 P x) = x.down.coeff 1 := by
  rw [derivative0, LinearMap.comp_apply, emptyEval_word0]
  rfl

private theorem derivative_b_two_zero :
    derivativeWord.comp ((bComplex k P).d 2 1).hom = 0 := by
  apply TensorProduct.ext'
  intro m t
  let f : TensorPower k 2 P →ₗ[k] ZMod 6 :=
    (derivativeWord.comp ((bComplex k P).d 2 1).hom).comp
      (TensorProduct.mk k P (TensorPower k 2 P) m)
  have hf : f = 0 := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro a
    have h := complex_d_two_tprod
      (l := NonUnitalAlgHom.lmul k P) (r := regularRight (k := k) (A := P))
      (h := fun a b m => regular_commute (k := k) (A := P) a (MulOpposite.unop b) m) m a
    rw [regularRight_apply] at h
    change ((bComplex k P).d 2 1).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      word1 (m * a 0) (a 1) - word1 m (a 0 * a 1) + word1 (a 1 * m) (a 0) at h
    have hv := congrArg derivativeWord h
    rw [map_add, map_sub, derivative_word, derivative_word, derivative_word] at hv
    change derivativeWord (((bComplex k P).d 2 1).hom
      (m ⊗ₜ[k] PiTensorProduct.tprod k a)) =
      (m.down * (a 0).down).coeff 0 * (a 1).down.coeff 1 -
        m.down.coeff 0 * ((a 0).down * (a 1).down).coeff 1 +
        ((a 1).down * m.down).coeff 0 * (a 0).down.coeff 1 at hv
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one,
      Polynomial.mul_coeff_zero] at hv
    exact hv.trans (by ring)
  exact DFunLike.congr_fun hf t

private theorem cyclic_word (x y : P) : (cyclicMap k P 1).hom (word1 x y) =
    -word1 y x := by
  have h := TensorPower.consCyclicOperator_tmul k P 1
    (Fin.cons x (fun _ : Fin 1 => y))
  have hc : (fun i : Fin 1 => Fin.cons x (fun _ : Fin 1 => y) i.castSucc) =
      (fun _ : Fin 1 => x) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  simpa only [Fin.tail_cons, pow_one, Fin.cons_succ, Fin.cons_zero, hc,
    neg_one_smul, word1] using h

private theorem derivative_horizontal_zero :
    derivativeWord.comp (𝟙 (chainLevel k P P 1) - cyclicMap k P 1).hom -
      derivative0.comp ((bPrimeComplex k P).d 1 0).hom = 0 := by
  apply TensorProduct.ext'
  intro m t
  let f : TensorPower k 1 P →ₗ[k] ZMod 6 :=
    (derivativeWord.comp (𝟙 (chainLevel k P P 1) - cyclicMap k P 1).hom -
      derivative0.comp ((bPrimeComplex k P).d 1 0).hom).comp
        (TensorProduct.mk k P (TensorPower k 1 P) m)
  have hf : f = 0 := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro a
    have ha : a = fun _ : Fin 1 => a 0 := by
      funext i
      exact congrArg a (Subsingleton.elim _ _)
    rw [ha]
    have hb := bPrimeComplex_d_one_tprod k P m (fun _ : Fin 1 => a 0)
    change ((bPrimeComplex k P).d 1 0).hom (word1 m (a 0)) = word0 P (m * a 0) at hb
    change derivativeWord (word1 m (a 0) - (cyclicMap k P 1).hom (word1 m (a 0))) -
      derivative0 (((bPrimeComplex k P).d 1 0).hom (word1 m (a 0))) = 0
    rw [cyclic_word, sub_neg_eq_add, map_add, derivative_word, derivative_word,
      hb, derivative0_word]
    change m.down.coeff 0 * (a 0).down.coeff 1 +
      (a 0).down.coeff 0 * m.down.coeff 1 - (m.down * (a 0).down).coeff 1 = 0
    rw [Polynomial.mul_coeff_one]
    ring
  exact DFunLike.congr_fun hf t

private abbrev Detector := ModuleCat.of k (ULift.{2} (ZMod 6))

private def detector01 : (K.X 0).X 1 ⟶ Detector :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    (derivativeWord.comp ULift.moduleEquiv.toLinearMap))

private def detector10 : (K.X 1).X 0 ⟶ Detector :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    (derivative0.comp ULift.moduleEquiv.toLinearMap))

private def degree1Cell (p q : ℕ) (h : p + q = 1) : (K.X p).X q ⟶ Detector := by
  by_cases hp : p = 0
  · subst p
    have hq : q = 1 := by omega
    subst q
    exact detector01
  · have hp' : p = 1 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    exact detector10

private def fullDegree1 : T.X 1 ⟶ Detector := K.totalDesc degree1Cell
private def ordinaryDegree1 : O.X 1 ⟶ Detector := (K.partialTotalι 1).f 1 ≫ fullDegree1

private theorem full_detector01 : K.ιTotal c 0 1 1 rfl ≫ fullDegree1 = detector01 := by
  rw [fullDegree1, HomologicalComplex₂.ι_totalDesc]
  simp only [degree1Cell, dif_pos rfl]

private theorem full_detector10 : K.ιTotal c 1 0 1 rfl ≫ fullDegree1 = detector10 := by
  rw [fullDegree1, HomologicalComplex₂.ι_totalDesc]
  simp only [degree1Cell, dif_neg (by decide : ¬ (1 : ℕ) = 0)]

private theorem cell02_detector_zero :
    K.ιTotal c 0 2 2 rfl ≫ T.d 2 1 ≫ fullDegree1 = 0 := by
  rw [← Category.assoc, cell02_d, Category.assoc, full_detector01]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  change ULift.up (derivativeWord (((bComplex k P).d 2 1).hom x)) = 0
  have h := DFunLike.congr_fun derivative_b_two_zero x
  exact congrArg ULift.up h

private theorem cell11_detector_zero :
    K.ιTotal c 1 1 2 rfl ≫ T.d 2 1 ≫ fullDegree1 = 0 := by
  rw [← Category.assoc, cell11_d, Preadditive.sub_comp,
    Category.assoc, Category.assoc, full_detector01, full_detector10]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  change ULift.up (derivativeWord
    ((𝟙 (chainLevel k P P 1) - cyclicMap k P 1).hom x) -
      derivative0 (((bPrimeComplex k P).d 1 0).hom x)) = 0
  have h := DFunLike.congr_fun derivative_horizontal_zero x
  exact congrArg ULift.up h

private theorem retained_detector (i : Fin 2) (q : ℕ) (h : i.val + q = 1) :
    K.partialTotalComponent 1 i q 1 h ≫ ordinaryDegree1 = degree1Cell i.val q h := by
  rw [ordinaryDegree1, ← Category.assoc,
    K.partialTotalComponent_comp_partialTotalι, fullDegree1,
    HomologicalComplex₂.ι_totalDesc]

private theorem ordinary_incoming_detector_zero : O.d 2 1 ≫ ordinaryDegree1 = 0 := by
  have hret (i : Fin 2) (q : ℕ) (h : i.val + q = 2) :
      K.partialTotalComponent 1 i q 2 h ≫ O.d 2 1 ≫ ordinaryDegree1 = 0 := by
    have hI := (K.partialTotalι 1).comm 2 1
    have he : K.partialTotalComponent 1 i q 2 h ≫ O.d 2 1 ≫ ordinaryDegree1 =
        K.ιTotal c i.val q 2 h ≫ T.d 2 1 ≫ fullDegree1 := by
      dsimp only [ordinaryDegree1]
      calc
        _ = K.partialTotalComponent 1 i q 2 h ≫
            (O.d 2 1 ≫ (K.partialTotalι 1).f 1) ≫ fullDegree1 := by
          simp only [Category.assoc]
        _ = K.partialTotalComponent 1 i q 2 h ≫
            ((K.partialTotalι 1).f 2 ≫ T.d 2 1) ≫ fullDegree1 :=
          congrArg (fun x => K.partialTotalComponent 1 i q 2 h ≫ x ≫ fullDegree1) hI.symm
        _ = _ := by rw [← Category.assoc,
          K.partialTotalComponent_comp_partialTotalι]; exact Category.assoc _ _ _
    rcases Nat.lt_two_iff.mp i.isLt with hi | hi
    · have hq : q = 2 := by omega
      subst q
      simpa only [hi] using he.trans cell02_detector_zero
    · have hq : q = 1 := by omega
      subst q
      simpa only [hi] using he.trans cell11_detector_zero
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  by_cases hi : i < 2
  · let i' : Fin 2 := ⟨i, hi⟩
    let e := ComplexShape.embeddingDownNatInitialSegment 1
    have hi' : e.f i' = i := rfl
    apply (cancel_epi ((K.stupidTruncXIso e hi').inv.f j)).1
    have hc := hret i' j hij
    unfold HomologicalComplex₂.partialTotalComponent at hc
    dsimp only at hc
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
      Category.assoc] using hc
  · have hz : IsZero (((K.firstStupidTrunc 1).X i).X j) := by
      apply (HomologicalComplex.eval (ModuleCat.{2} k) c j).map_isZero
      apply K.isZero_stupidTrunc_X (ComplexShape.embeddingDownNatInitialSegment 1)
      intro a ha
      change a.val = i at ha
      omega
    exact hz.eq_of_src _ _

private theorem ordinary_cycles_detector_zero :
    (O.sc 1).toCycles ≫ (O.iCycles 1 ≫ ordinaryDegree1) = 0 := by
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change O.d (c.prev 1) 1 ≫ ordinaryDegree1 = 0
  rw [c.prev_eq' (show c.Rel 2 1 from rfl)]
  exact ordinary_incoming_detector_zero

private def ordinaryDecode : O.homology 1 ⟶ Detector :=
  (O.sc 1).descHomology (O.iCycles 1 ≫ ordinaryDegree1) ordinary_cycles_detector_zero

private theorem ordinary_decode_class (x : O.X 1) (hx : (O.sc 1).g x = 0) :
    ordinaryDecode (moduleCatCycleClass O 1 x hx) = ordinaryDegree1 x := by
  let z : O.cycles 1 := (O.sc 1).cyclesMk x hx
  have h := ConcreteCategory.congr_hom
    ((O.sc 1).π_descHomology (O.iCycles 1 ≫ ordinaryDegree1)
      ordinary_cycles_detector_zero) z
  change ordinaryDecode (moduleCatCycleClass O 1 x hx) =
    ordinaryDegree1 (O.iCycles 1 z) at h
  exact h.trans (congrArg ordinaryDegree1.hom (moduleCat_iCycles_cyclesMk O 1 x hx))

private abbrev Input := ModuleCat.of k (ULift.{2} P)

private def word0Linear : P →ₗ[k] chainLevel k P P 0 :=
  (TensorProduct.mk k P (TensorPower k 0 P)).flip
    (PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i))

private def liftedWord0 : Input ⟶ (K.X 2).X 0 :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    (word0Linear.comp ULift.moduleEquiv.toLinearMap))

private def x₂ : Input ⟶ T.X 2 := liftedWord0 ≫ K.ιTotal c 2 0 2 rfl
private def x₁ : Input ⟶ O.X 1 := liftedWord0 ≫ K.partialTotalComponent 1 1 0 1 rfl
private def x₃ : Input ⟶ Q.X 2 := x₂ ≫ (cokernel.π (K.partialTotalι 1)).f 2
private def x₀ : Input ⟶ T.X 0 := liftedWord0 ≫ K.ιTotal c 0 0 0 rfl

private theorem lift_differential : x₁ ≫ (K.partialTotalι 1).f 1 = x₂ ≫ T.d 2 1 := by
  rw [x₁, x₂, Category.assoc, Category.assoc,
    K.partialTotalComponent_comp_partialTotalι, cell20_d, norm_zero, L.map_id,
    Category.id_comp]

private theorem quotient_cycle_map : x₃ ≫ Q.d 2 1 = 0 := by
  have hz : (K.partialTotalι 1).f 1 ≫ (cokernel.π (K.partialTotalι 1)).f 1 = 0 := by
    exact (HomologicalComplex.comp_f (K.partialTotalι 1)
      (cokernel.π (K.partialTotalι 1)) 1).symm.trans
      (HomologicalComplex.congr_hom (cokernel.condition (K.partialTotalι 1)) 1)
  rw [x₃, Category.assoc, ← (cokernel.π (K.partialTotalι 1)).comm,
    ← Category.assoc, ← lift_differential, Category.assoc, hz, comp_zero]

private theorem retained_cycle_map : x₁ ≫ O.d 1 0 = 0 := by
  apply (cancel_mono ((K.partialTotalι 1).f 0)).1
  rw [comp_zero, Category.assoc, ← (K.partialTotalι 1).comm,
    ← Category.assoc, lift_differential, Category.assoc, T.d_comp_d, comp_zero]

private theorem zero_cycle_map : x₀ ≫ (T.sc 0).g = 0 := by
  change x₀ ≫ T.d 0 (c.next 0) = 0
  rw [ChainComplex.next_nat_zero, T.shape 0 0 (by decide), comp_zero]

private def qCycle : Input ⟶ Q.cycles 2 :=
  Q.liftCycles x₃ 1 (ChainComplex.next_nat_succ 1) quotient_cycle_map

private def bCycle : Input ⟶ O.cycles 1 :=
  O.liftCycles x₁ 0 (ChainComplex.next_nat_succ 0) retained_cycle_map

private def zCycle : Input ⟶ T.cycles 0 := (T.sc 0).liftCycles x₀ zero_cycle_map
private def zeroClassMap : Input ⟶ T.homology 0 := zCycle ≫ T.homologyπ 0

private theorem tail_comparison_i : D.tailCyclesComparison 0 ≫ T.iCycles 0 =
    Q.iCycles 2 ≫ tailCoordinate := by
  have h := D.tailCyclesComparison_iCycles 0
  change D.tailCyclesComparison 0 ≫ T.iCycles 0 = Q.iCycles 2 ≫
    (Q.extendXIso (ComplexShape.embeddingDownNatToIntShift 0) rfl).inv ≫
      (cyclicTwoColumnTailIsoAtHeight.{0, 1, 2} k P).hom.f (2 : ℤ) ≫
        (𝟙 ((T.extend (ComplexShape.embeddingDownNatToIntShift 2)).X 2)) ≫
          (HomologicalComplex.extendDownNatToIntShiftXIso T 2 0).hom at h
  simpa only [Category.id_comp, ← integer_tail_coordinate, Category.assoc] using h

private theorem tail_qCycle : qCycle ≫ D.tailCyclesComparison 0 = zCycle := by
  apply (cancel_mono (T.iCycles 0)).1
  calc
    _ = qCycle ≫ (Q.iCycles 2 ≫ tailCoordinate) := by
      rw [Category.assoc, tail_comparison_i]
    _ = x₃ ≫ tailCoordinate := by rw [← Category.assoc, qCycle, Q.liftCycles_i]
    _ = x₀ := by
      rw [x₃, x₂, x₀, Category.assoc, Category.assoc, surviving_tail_cell]
    _ = zCycle ≫ T.iCycles 0 := (ShortComplex.liftCycles_i (T.sc 0) x₀ zero_cycle_map).symm

private theorem tail_qClass : (qCycle ≫ Q.homologyπ 2) ≫ (D.tailHomologyIso 0).hom =
    zeroClassMap := by
  rw [Category.assoc, CategoryTheory.ConnesSBIPresentation.homologyπ_tailHomologyIso_hom,
    ← Category.assoc, tail_qCycle]
  rfl

private theorem native_boundary : qCycle ≫ Q.homologyπ 2 ≫ D.shortExact.δ 2 1 rfl =
    bCycle ≫ O.homologyπ 1 := by
  exact D.shortExact.δ_eq 2 1 rfl x₃ quotient_cycle_map x₂ rfl x₁ lift_differential
    0 (ChainComplex.next_nat_succ 0)

private theorem ordinary_comparison_inv : (D.hIso 1).inv = 𝟙 (O.homology 1) := by
  have hh : (D.hIso 1).hom = 𝟙 (O.homology 1) := by
    change HomologicalComplex.homologyMap (𝟙 O) 1 = 𝟙 (O.homology 1)
    exact HomologicalComplex.homologyMap_id O 1
  apply (cancel_mono (D.hIso 1).hom).1
  simpa only [hh, Category.comp_id, Category.id_comp] using (D.hIso 1).inv_hom_id

private theorem B0_cycle_map : zeroClassMap ≫ D.B 0 = bCycle ≫ O.homologyπ 1 := by
  calc
    _ = ((qCycle ≫ Q.homologyπ 2) ≫ (D.tailHomologyIso 0).hom) ≫ D.B 0 :=
      congrArg (fun z => z ≫ D.B 0) tail_qClass.symm
    _ = qCycle ≫ Q.homologyπ 2 ≫ D.shortExact.δ 2 1 rfl := by
      simp only [CategoryTheory.ConnesSBIPresentation.B, ordinary_comparison_inv,
        Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
    _ = _ := native_boundary

private theorem B0_detector_map : zeroClassMap ≫ D.B 0 ≫ ordinaryDecode =
    x₁ ≫ ordinaryDegree1 := by
  rw [← Category.assoc, B0_cycle_map, Category.assoc]
  change bCycle ≫ ((O.sc 1).homologyπ ≫
    (O.sc 1).descHomology (O.iCycles 1 ≫ ordinaryDegree1)
      ordinary_cycles_detector_zero) = _
  rw [ShortComplex.π_descHomology, ← Category.assoc, bCycle, O.liftCycles_i]

private theorem zero_class_value (x : P) : zeroClassMap (ULift.up x) = liftedClass0 P x := by
  have h := moduleCatCycleClass_liftCycles T 0 x₀ zero_cycle_map (ULift.up x)
  exact h.symm

private theorem B0_detects (x : P) :
    (ordinaryDecode (D.B 0 (liftedClass0 P x))).down = x.down.coeff 1 := by
  have h := ConcreteCategory.congr_hom B0_detector_map (ULift.up x)
  have hcell := ConcreteCategory.congr_hom
    (retained_detector (1 : Fin 2) 0 rfl) (liftedWord0 (ULift.up x))
  change ordinaryDecode (D.B 0 (zeroClassMap (ULift.up x))) =
    ordinaryDegree1 (x₁ (ULift.up x)) at h
  rw [zero_class_value] at h
  have hv : ordinaryDegree1 (x₁ (ULift.up x)) = ULift.up (x.down.coeff 1) := by
    change ordinaryDegree1 ((K.partialTotalComponent 1 1 0 1 rfl).hom
      (liftedWord0 (ULift.up x))) = _
    have he : degree1Cell 1 0 rfl = detector10 := by
      simp only [degree1Cell, dif_neg (by decide : ¬ (1 : ℕ) = 0)]
    rw [he] at hcell
    exact hcell.trans (congrArg ULift.up (derivative0_word x))
  exact congrArg ULift.down (h.trans hv)


private theorem trace_word0 (B : Type v) [Ring B] [Algebra k B]
    (r : ℕ) (b : Fin r) (x : B) :
    generalizedTrace k (Fin r) 0
      (word0 (Matrix (Fin r) (Fin r) B) (Matrix.single b b x)) = word0 B x := by
  dsimp only [word0]
  rw [generalizedTrace_zero, Matrix.trace_single_eq_same]

private theorem trace_lifted_class0 (B : Type v) [Ring B] [Algebra k B]
    (r : ℕ) (b : Fin r) (x : B) :
    (homologyMap (cyclicTotalTraceAtHeight.{0, v, 2} k B r) 0).hom
        (liftedClass0 (Matrix (Fin r) (Fin r) B) (Matrix.single b b x)) =
      liftedClass0 B x := by
  let φ := cyclicBicomplexTraceAtHeight.{0, v, 2} k B r
  let y := ULift.up (word0 (Matrix (Fin r) (Fin r) B) (Matrix.single b b x))
  have h := totalClass_map φ y
  have he : ((φ.f 0).f 0).hom y = ULift.up (word0 B x) := by
    rw [cyclicBicomplexTraceAtHeight_f_f_up]
    exact congrArg ULift.up (trace_word0 B r b x)
  exact h.trans (congrArg (totalClass (liftedBicomplex B)) he)

end Scalar

namespace Values

open Scalar

universe a b

private abbrev C := ModuleCat.{2} k
private abbrev D := ModuleCat.{3} k
private abbrev E := ModuleCat.{4} k
private abbrev F : C ⥤ D := ModuleCat.uliftFunctor.{3, 2} k
private abbrev G : D ⥤ E := ModuleCat.uliftFunctor.{4, 3} k
private abbrev I := Fin 1
private abbrev J := Fin 2

private instance : PreservesFiniteLimits F :=
  (((Functor.exact_tfae F).out 2 4).mp (ModuleCat.uliftFunctor_map_exact k)).1
private instance : PreservesFiniteColimits F :=
  (((Functor.exact_tfae F).out 2 4).mp (ModuleCat.uliftFunctor_map_exact k)).2
private instance : PreservesFiniteLimits G :=
  (((Functor.exact_tfae G).out 2 4).mp (ModuleCat.uliftFunctor_map_exact k)).1
private instance : PreservesFiniteColimits G :=
  (((Functor.exact_tfae G).out 2 4).mp (ModuleCat.uliftFunctor_map_exact k)).2
private instance : PreservesColimitsOfShape J F := by infer_instance
private instance : PreservesColimitsOfShape J G := by infer_instance
private instance : HasColimitsOfSize.{0, 0} C := ModuleCat.hasColimitsOfSize.{0, 0, 2, 0}
private instance : HasColimitsOfSize.{0, 0} D := ModuleCat.hasColimitsOfSize.{0, 0, 3, 0}
private instance : HasColimitsOfSize.{0, 0} E := ModuleCat.hasColimitsOfSize.{0, 0, 4, 0}

private def selector : I ⥤ J := (Functor.const I).obj (1 : J)
private def toPoint : J ⥤ I := (Functor.const J).obj (0 : I)

private def selectionAdjunction : toPoint ⊣ selector :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun j i =>
        { toFun := fun _ => homOfLE (show j ≤ (1 : J) from le_top)
          invFun := fun _ => homOfLE (show (0 : I) ≤ i from Fin.zero_le i)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

private instance : selector.Final := Functor.final_of_adjunction selectionAdjunction

private abbrev basisUnit : ModuleCat.{a} k := ModuleCat.of k (ULift.{a} k)
private abbrev basisOne : basisUnit.{a} := ULift.up (1 : k)

private def pointMap {M : ModuleCat.{a} k} (x : M) : basisUnit.{a} ⟶ M :=
  ModuleCat.ofHom
    (((LinearMap.id : k →ₗ[k] k).smulRight x).comp ULift.moduleEquiv.toLinearMap)

private theorem pointMap_one {M : ModuleCat.{a} k} (x : M) :
    (pointMap x).hom basisOne = x := by
  change (1 : k) • x = x
  exact one_smul k x

private theorem pointMap_cycle (K : ChainComplex (ModuleCat.{a} k) ℕ)
    (n : ℕ) (x : K.X n) (hx : (K.sc n).g x = 0) : pointMap x ≫ (K.sc n).g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨r⟩
  change (K.sc n).g.hom (r • x) = 0
  rw [map_smul, hx, smul_zero]

private def sourceClassMap (K : ChainComplex (ModuleCat.{a} k) ℕ)
    (n : ℕ) (x : K.X n) (hx : (K.sc n).g x = 0) : basisUnit.{a} ⟶ K.homology n :=
  K.liftCycles (pointMap x) (c.next n) rfl (pointMap_cycle K n x hx) ≫ K.homologyπ n

private theorem sourceClassMap_one (K : ChainComplex (ModuleCat.{a} k) ℕ)
    (n : ℕ) (x : K.X n) (hx : (K.sc n).g x = 0) :
    (sourceClassMap K n x hx).hom basisOne = moduleCatCycleClass K n x hx := by
  have h := moduleCatCycleClass_liftCycles K n (pointMap x) (pointMap_cycle K n x hx) basisOne
  rw [pointMap_one] at h
  exact h.symm

private def liftedClass (K : ChainComplex (ModuleCat.{a} k) ℕ)
    (n : ℕ) (x : K.X n) (hx : (K.sc n).g x = 0) :
    (((ModuleCat.uliftFunctor.{b, a} k).mapHomologicalComplex c).obj K).homology n := by
  let Φ := ModuleCat.uliftFunctor.{b, a} k
  let KF := (Φ.mapHomologicalComplex c).obj K
  let hF : Φ.map (pointMap x) ≫ KF.d n (c.next n) = 0 :=
    (Φ.map_comp (pointMap x) (K.d n (c.next n))).symm.trans
      ((congrArg Φ.map (pointMap_cycle K n x hx)).trans (Φ.map_zero _ _))
  exact ((KF.liftCycles (Φ.map (pointMap x)) (c.next n) rfl hF ≫
    KF.homologyπ n).hom (ULift.up basisOne))

private theorem up_cycle (K : ChainComplex (ModuleCat.{a} k) ℕ)
    (n : ℕ) (x : K.X n) (hx : (K.sc n).g x = 0) :
    ((((ModuleCat.uliftFunctor.{b, a} k).mapHomologicalComplex c).obj K).sc n).g
      (ULift.up x) = 0 := by
  change ULift.up ((K.sc n).g x) = 0
  rw [hx]
  rfl

private theorem liftedClass_raw (K : ChainComplex (ModuleCat.{a} k) ℕ)
    (n : ℕ) (x : K.X n) (hx : (K.sc n).g x = 0) :
    liftedClass.{a, b} K n x hx =
      moduleCatCycleClass (((ModuleCat.uliftFunctor.{b, a} k).mapHomologicalComplex c).obj K)
        n (ULift.up x) (up_cycle.{a, b} K n x hx) := by
  let Φ := ModuleCat.uliftFunctor.{b, a} k
  let KF := (Φ.mapHomologicalComplex c).obj K
  let hF : Φ.map (pointMap x) ≫ KF.d n (c.next n) = 0 :=
    (Φ.map_comp (pointMap x) (K.d n (c.next n))).symm.trans
      ((congrArg Φ.map (pointMap_cycle K n x hx)).trans (Φ.map_zero _ _))
  have h := moduleCatCycleClass_liftCycles KF n (Φ.map (pointMap x)) hF
    (ULift.up basisOne)
  change moduleCatCycleClass KF n (ULift.up ((pointMap x).hom basisOne)) _ =
    liftedClass K n x hx at h
  rw [pointMap_one] at h
  exact h.symm

private theorem liftedClass_coordinate (K : ChainComplex (ModuleCat.{a} k) ℕ)
    (n : ℕ) (x : K.X n) (hx : (K.sc n).g x = 0) :
    ((HomologicalComplex.mapHomologyFunctorIso n (ModuleCat.uliftFunctor.{b, a} k)).app K).hom
        (liftedClass.{a, b} K n x hx) = ULift.up (moduleCatCycleClass K n x hx) := by
  let Φ := ModuleCat.uliftFunctor.{b, a} k
  have h := HomologicalComplex.mapCycleClass_homologyIso Φ K n (c.next n) rfl
    (pointMap x) (pointMap_cycle K n x hx)
  have hv := ConcreteCategory.congr_hom h (ULift.up basisOne)
  change ((HomologicalComplex.mapHomologyFunctorIso n Φ).app K).hom
      (liftedClass K n x hx) = ULift.up ((sourceClassMap K n x hx).hom basisOne) at hv
  rw [sourceClassMap_one] at hv
  exact hv

private def twiceClass (K : ChainComplex C ℕ) (n : ℕ) (x : K.X n)
    (hx : (K.sc n).g x = 0) :
    ((G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K)).homology n :=
  liftedClass.{3, 4} ((F.mapHomologicalComplex c).obj K) n (ULift.up x)
    (up_cycle.{2, 3} K n x hx)

private def directClass (K : ChainComplex C ℕ) (n : ℕ) (x : K.X n)
    (hx : (K.sc n).g x = 0) : (((F ⋙ G).mapHomologicalComplex c).obj K).homology n :=
  moduleCatCycleClass (((F ⋙ G).mapHomologicalComplex c).obj K) n
    (ULift.up (ULift.up x))
    (up_cycle.{3, 4} ((F.mapHomologicalComplex c).obj K) n (ULift.up x)
      (up_cycle.{2, 3} K n x hx))

private theorem twiceClass_raw (K : ChainComplex C ℕ) (n : ℕ) (x : K.X n)
    (hx : (K.sc n).g x = 0) : twiceClass K n x hx = directClass K n x hx :=
  liftedClass_raw.{3, 4} ((F.mapHomologicalComplex c).obj K) n (ULift.up x)
    (up_cycle.{2, 3} K n x hx)

private theorem directClass_coordinate (K : ChainComplex C ℕ) (n : ℕ) (x : K.X n)
    (hx : (K.sc n).g x = 0) :
    ((HomologicalComplex.mapHomologyFunctorIso n (F ⋙ G)).app K).hom
        (directClass K n x hx) = ULift.up (ULift.up (moduleCatCycleClass K n x hx)) := by
  have h := (K.sc n).mapHomologyIso_comp_hom F G
  have hv := ConcreteCategory.congr_hom h (directClass K n x hx)
  change ((HomologicalComplex.mapHomologyFunctorIso n (F ⋙ G)).app K).hom
      (directClass K n x hx) =
    (G.map ((HomologicalComplex.mapHomologyFunctorIso n F).app K).hom)
      (((HomologicalComplex.mapHomologyFunctorIso n G).app
        ((F.mapHomologicalComplex c).obj K)).hom (directClass K n x hx)) at hv
  rw [← twiceClass_raw, twiceClass, liftedClass_coordinate] at hv
  change ((HomologicalComplex.mapHomologyFunctorIso n (F ⋙ G)).app K).hom
      (directClass K n x hx) =
    ULift.up (((HomologicalComplex.mapHomologyFunctorIso n F).app K).hom
      (moduleCatCycleClass ((F.mapHomologicalComplex c).obj K) n (ULift.up x)
        (up_cycle.{2, 3} K n x hx))) at hv
  rw [← liftedClass_raw, liftedClass_coordinate] at hv
  exact hv


private abbrev last : J := 1
private abbrev lastTerminal : IsTerminal last := isTerminalTop
private instance : IsConnected J := isConnected_of_isTerminal J lastTerminal

private def sizeDiagram : J ⥤ ℕ where
  obj j := j.val + 1
  map f := homOfLE (Nat.add_le_add_right (leOfHom f) 1)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev family :=
  sizeDiagram ⋙ StableCyclicSBI.finitePresentationDiagramAt.{0, 1, 2} k P
private abbrev sourceSBI := family ⋙ ConnesSBIPresentation.sbiDiagramFunctor (A := C)
private abbrev directSBI := family ⋙ ConnesSBIPresentation.mapFunctor (F ⋙ G) ⋙
  ConnesSBIPresentation.sbiDiagramFunctor (A := E)
private abbrev twiceSBI := family ⋙ ConnesSBIPresentation.mapFunctor F ⋙
  ConnesSBIPresentation.mapFunctor G ⋙ ConnesSBIPresentation.sbiDiagramFunctor (A := E)

private abbrev matrix (r : ℕ) := Matrix (Fin (r + 1)) (Fin (r + 1)) P
private abbrev matrixBicomplex (r : ℕ) := liftedBicomplex (matrix r)
private abbrev matrixTotal (r : ℕ) := (matrixBicomplex r).total c
private abbrev matrixPresentation (r : ℕ) :=
  (StableCyclicSBI.finitePresentationDiagramAt.{0, 1, 2} k P).obj r

private def matrixClass (r : ℕ) (x : P) : (matrixTotal r).homology 0 :=
  liftedClass0 (matrix r) (Matrix.single (0 : Fin (r + 1)) 0 x)

private def matrixPoint (r : ℕ) (x : P) : (matrixTotal r).X 0 :=
  totalPoint (matrixBicomplex r)
    (ULift.up (word0 (matrix r) (Matrix.single (0 : Fin (r + 1)) 0 x)))

private theorem matrix_class_raw (r : ℕ) (x : P) :
    matrixClass r x = moduleCatCycleClass (matrixTotal r) 0 (matrixPoint r x)
      (cycle0 _ _) := rfl

private theorem zeroExtend_corner (x : P) :
    Matrix.zeroExtend (by decide : 2 ≤ 3) (Matrix.single (0 : Fin 2) 0 x) =
      Matrix.single (0 : Fin 3) 0 x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.zeroExtend, Matrix.single]

private theorem map_word0 {B : Type v} {A : Type w}
    [Ring B] [Ring A] [Algebra k B] [Algebra k A] (f : B →ₗ[k] A) (x : B) :
    TensorPower.consLevelMap f 0 (word0 B x) = word0 A (f x) := by
  dsimp only [TensorPower.consLevelMap, word0]
  rw [TensorProduct.map_tmul, PiTensorProduct.map_tprod]
  apply congrArg (fun a : Fin 0 → A => f x ⊗ₜ[k] PiTensorProduct.tprod k a)
  funext i
  exact Fin.elim0 i

private abbrev inclusion :=
  Matrix.zeroExtendAlgHom (k := k) (A := P) (by decide : 2 ≤ 3)

private theorem stage_map_class (x : P) :
    (sourceSBI.map (homOfLE (by decide : (0 : J) ≤ 1))).hcMap 0 (matrixClass 1 x) =
      matrixClass 2 x := by
  let φ := cyclicBicomplexMapAtHeight.{0, 1, 1, 2} inclusion
  have h := totalClass_map φ
    (ULift.up (word0 (matrix 1) (Matrix.single (0 : Fin 2) 0 x)))
  have hv : ((φ.f 0).f 0).hom
      (ULift.up (word0 (matrix 1) (Matrix.single (0 : Fin 2) 0 x))) =
      ULift.up (word0 (matrix 2) (Matrix.single (0 : Fin 3) 0 x)) := by
    rw [cyclicBicomplexMapAtHeight_f_f_up, map_word0]
    exact congrArg (fun y => ULift.up (word0 (matrix 2) y)) (zeroExtend_corner x)
  exact h.trans (congrArg (totalClass (matrixBicomplex 2)) hv)

private abbrev corner (r : ℕ) := cornerAlgHom k P (Fin (r + 1)) (0 : Fin (r + 1))
private abbrev cornerTotal (r : ℕ) := cyclicTotalMapAtHeight.{0, 1, 1, 2} (corner r)
private abbrev cornerSBI (r : ℕ) :=
  cyclicSBIDiagramMapAtHeight.{0, 1, 2, 1} k P (corner r)

private def matrixFivePoint (r : ℕ) : (matrixTotal r).X 2 :=
  (cornerTotal r).f 2 fiveCyclePoint

private theorem matrix_five_cycle (r : ℕ) :
    ((matrixTotal r).sc 2).g (matrixFivePoint r) = 0 := by
  have h := ConcreteCategory.congr_hom ((cornerTotal r).comm 2 1) fiveCyclePoint
  change (matrixTotal r).d 2 1 ((cornerTotal r).f 2 fiveCyclePoint) =
    (cornerTotal r).f 1 (T.d 2 1 fiveCyclePoint) at h
  change (matrixTotal r).d 2 (c.next 2) (matrixFivePoint r) = 0
  rw [ChainComplex.next_nat_succ 1]
  have hf : T.d 2 1 fiveCyclePoint = 0 := by
    have hf := five_cycle
    change T.d 2 (c.next 2) fiveCyclePoint = 0 at hf
    rw [ChainComplex.next_nat_succ 1] at hf
    exact hf
  exact h.trans (by rw [hf, map_zero])

private def matrixFiveClass (r : ℕ) : (matrixTotal r).homology 2 :=
  moduleCatCycleClass (matrixTotal r) 2 (matrixFivePoint r) (matrix_five_cycle r)

private theorem corner_five_class (r : ℕ) :
    (cornerSBI r).hcMap 2 fiveCycleClass = matrixFiveClass r := by
  change homologyMap (cornerTotal r) 2
    (moduleCatCycleClass T 2 fiveCyclePoint five_cycle) = _
  exact moduleCatCycleClass_naturality (cornerTotal r) 2 fiveCyclePoint five_cycle

private theorem corner_class0 (r : ℕ) (x : P) :
    (cornerSBI r).hcMap 0 (liftedClass0 P x) = matrixClass r x := by
  let ψ := cyclicBicomplexMapAtHeight.{0, 1, 1, 2} (corner r)
  have h := totalClass_map ψ (ULift.up (word0 P x))
  have he : ((ψ.f 0).f 0).hom (ULift.up (word0 P x)) =
      ULift.up (word0 (matrix r) (Matrix.single (0 : Fin (r + 1)) 0 x)) := by
    rw [cyclicBicomplexMapAtHeight_f_f_up, map_word0]
    rfl
  exact h.trans (congrArg (totalClass (matrixBicomplex r)) he)

private theorem matrix_S0_five (r : ℕ) :
    ((StableCyclicSBI.finiteSBIDiagramAt.{0, 1, 2} k P).obj r).S 0 (matrixFiveClass r) =
      matrixClass r five := by
  have h := ConcreteCategory.congr_hom ((cornerSBI r).S_naturality 0) fiveCycleClass
  change (cornerSBI r).hcMap 0 (Scalar.D.S 0 fiveCycleClass) =
    ((StableCyclicSBI.finiteSBIDiagramAt.{0, 1, 2} k P).obj r).S 0
      ((cornerSBI r).hcMap 2 fiveCycleClass) at h
  rw [periodicity_five_class, corner_five_class, corner_class0] at h
  exact h.symm

private abbrev matrixOrdinary (r : ℕ) := (matrixBicomplex r).partialTotal 1

private def matrixOrdinaryPoint (r : ℕ) (x : P) : (matrixOrdinary r).X 0 :=
  ((matrixBicomplex r).partialTotalComponent 1 0 0 0 rfl).hom
    (ULift.up (word0 (matrix r) (Matrix.single (0 : Fin (r + 1)) 0 x)))

private def matrixOrdinaryClass (r : ℕ) (x : P) : (matrixOrdinary r).homology 0 :=
  moduleCatCycleClass (matrixOrdinary r) 0 (matrixOrdinaryPoint r x) (cycle0 _ _)

private theorem matrix_I0_map (r : ℕ) :
    (matrixPresentation r).I 0 = homologyMap ((matrixBicomplex r).partialTotalι 1) 0 := by
  have h : ((matrixPresentation r).hIso 0).hom = 𝟙 ((matrixOrdinary r).homology 0) := by
    change homologyMap (𝟙 (matrixOrdinary r)) 0 = 𝟙 ((matrixOrdinary r).homology 0)
    exact HomologicalComplex.homologyMap_id (matrixOrdinary r) 0
  change ((matrixPresentation r).hIso 0).hom ≫
    homologyMap ((matrixBicomplex r).partialTotalι 1) 0 = _
  exact (congrArg (fun f => f ≫ homologyMap ((matrixBicomplex r).partialTotalι 1) 0) h).trans
    (Category.id_comp _)

private theorem matrix_I0_class (r : ℕ) (x : P) :
    (matrixPresentation r).I 0 (matrixOrdinaryClass r x) = matrixClass r x := by
  rw [matrix_I0_map]
  have hp : ((matrixBicomplex r).partialTotalι 1).f 0 (matrixOrdinaryPoint r x) =
      matrixPoint r x :=
    ConcreteCategory.congr_hom
      ((matrixBicomplex r).partialTotalComponent_comp_partialTotalι 1 0 0 0 rfl)
        (ULift.up (word0 (matrix r) (Matrix.single (0 : Fin (r + 1)) 0 x)))
  have h := moduleCatCycleClass_naturality ((matrixBicomplex r).partialTotalι 1) 0
    (matrixOrdinaryPoint r x) (cycle0 _ _)
  exact h.trans (congrArg (fun z : (matrixTotal r).X 0 =>
    moduleCatCycleClass (matrixTotal r) 0 z (cycle0 _ _)) hp)


private abbrev traceSBI (r : ℕ) :=
  StableCyclicSBI.finiteTraceSBIDiagramMapAt.{0, 1, 2} k P r

private theorem trace_class0 (r : ℕ) (x : P) :
    (traceSBI r).hcMap 0 (matrixClass r x) = liftedClass0 P x := by
  rw [StableCyclicSBI.finite_trace_sbi_hcMap]
  exact trace_lifted_class0 P (r + 1) 0 x

private abbrev directPresentation (r : ℕ) :=
  (ConnesSBIPresentation.mapFunctor (F ⋙ G)).obj (matrixPresentation r)
private abbrev twicePresentation (r : ℕ) :=
  (ConnesSBIPresentation.mapFunctor G).obj
    ((ConnesSBIPresentation.mapFunctor F).obj (matrixPresentation r))
private abbrev compositionIso (r : ℕ) :=
  ConnesSBIPresentation.sbiMapFunctorCompIso F G (matrixPresentation r)

private def directClass0 (r : ℕ) (x : P) : (directPresentation r).HC 0 :=
  directClass (matrixTotal r) 0 (matrixPoint r x) (cycle0 _ _)
private def twiceClass0 (r : ℕ) (x : P) : (twicePresentation r).HC 0 :=
  twiceClass (matrixTotal r) 0 (matrixPoint r x) (cycle0 _ _)
private def directClass2 (r : ℕ) : (directPresentation r).HC 2 :=
  directClass (matrixTotal r) 2 (matrixFivePoint r) (matrix_five_cycle r)
private def twiceClass2 (r : ℕ) : (twicePresentation r).HC 2 :=
  twiceClass (matrixTotal r) 2 (matrixFivePoint r) (matrix_five_cycle r)
private def directOrdinaryClass0 (r : ℕ) (x : P) : (directPresentation r).ordinary.homology 0 :=
  directClass (matrixOrdinary r) 0 (matrixOrdinaryPoint r x) (cycle0 _ _)
private def twiceOrdinaryClass0 (r : ℕ) (x : P) : (twicePresentation r).ordinary.homology 0 :=
  twiceClass (matrixOrdinary r) 0 (matrixOrdinaryPoint r x) (cycle0 _ _)

private def directTrace (r : ℕ) : (directPresentation r).sbiDiagram ⟶
    (NatSBIDiagram.mapFunctor (F ⋙ G)).obj Scalar.D.sbiDiagram :=
  (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom ≫
    (NatSBIDiagram.mapFunctor (F ⋙ G)).map (traceSBI r)

private def unlift2 (M : C) : ((F ⋙ G).obj M) →ₗ[k] M :=
  ULift.moduleEquiv.toLinearMap.comp ULift.moduleEquiv.toLinearMap

private def loweredBoundary : ((F ⋙ G).obj (O.homology 1)) →ₗ[k] ZMod 6 :=
  (ULift.moduleEquiv.toLinearMap : Detector →ₗ[k] ZMod 6).comp
    ((unlift2 Detector).comp ((F ⋙ G).map ordinaryDecode).hom)

private def loweredPolynomial (n : ℕ) : ((F ⋙ G).obj (T.homology 0)) →ₗ[k] ZMod 6 :=
  (coefficient n).comp
    ((ULift.moduleEquiv.toLinearMap : L.obj (ModuleCat.of k P) →ₗ[k] P).comp
      ((unlift2 (L.obj (ModuleCat.of k P))).comp ((F ⋙ G).map (liftedScalarDecode P)).hom))

private def boundaryDecoder (r : ℕ) : (directPresentation r).ordinary.homology 1 →ₗ[k] ZMod 6 :=
  loweredBoundary.comp ((directTrace r).hMap 1).hom

private def polynomialDecoder (r n : ℕ) : (directPresentation r).HC 0 →ₗ[k] ZMod 6 :=
  (loweredPolynomial n).comp ((directTrace r).hcMap 0).hom

private theorem stage_coordinate0 (r : ℕ) (x : P) :
    (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hcMap 0
      (directClass0 r x) = ULift.up (ULift.up (matrixClass r x)) :=
  directClass_coordinate (matrixTotal r) 0 (matrixPoint r x) (cycle0 _ _)

private theorem stage_coordinate2 (r : ℕ) :
    (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hcMap 2
      (directClass2 r) = ULift.up (ULift.up (matrixFiveClass r)) :=
  directClass_coordinate (matrixTotal r) 2 (matrixFivePoint r) (matrix_five_cycle r)

private theorem stage_coordinate_ordinary (r : ℕ) (x : P) :
    (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hMap 0
      (directOrdinaryClass0 r x) = ULift.up (ULift.up (matrixOrdinaryClass r x)) :=
  directClass_coordinate (matrixOrdinary r) 0 (matrixOrdinaryPoint r x) (cycle0 _ _)

private theorem composition_class (r : ℕ) (n : ℕ) (x : (matrixTotal r).X n)
    (hx : ((matrixTotal r).sc n).g x = 0) :
    (compositionIso r).hom.hcMap n (twiceClass (matrixTotal r) n x hx) =
      directClass (matrixTotal r) n x hx := by
  rw [ConnesSBIPresentation.sbi_mapFunctor_comp_iso_hcMap_native]
  have he : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app
      (matrixTotal r) = 𝟙 (((F ⋙ G).mapHomologicalComplex c).obj (matrixTotal r)) := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  rw [he, HomologicalComplex.homologyMap_id]
  exact twiceClass_raw (matrixTotal r) n x hx

private theorem composition_ordinary_class (r : ℕ) (x : P) :
    (compositionIso r).hom.hMap 0 (twiceOrdinaryClass0 r x) = directOrdinaryClass0 r x := by
  rw [ConnesSBIPresentation.sbi_mapFunctor_comp_iso_hMap_native]
  have he : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app
      (matrixOrdinary r) = 𝟙 (((F ⋙ G).mapHomologicalComplex c).obj (matrixOrdinary r)) := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  rw [he, HomologicalComplex.homologyMap_id]
  exact twiceClass_raw (matrixOrdinary r) 0 (matrixOrdinaryPoint r x) (cycle0 _ _)

private theorem direct_trace_class0 (r : ℕ) (x : P) :
    (directTrace r).hcMap 0 (directClass0 r x) = ULift.up (ULift.up (liftedClass0 P x)) := by
  change ((F ⋙ G).map ((traceSBI r).hcMap 0))
    ((ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hcMap 0
      (directClass0 r x)) = _
  rw [stage_coordinate0]
  change ULift.up (ULift.up ((traceSBI r).hcMap 0 (matrixClass r x))) = _
  exact congrArg (fun z => ULift.up (ULift.up z)) (trace_class0 r x)

private theorem direct_trace_B (r : ℕ) (x : P) :
    (directTrace r).hMap 1 ((directPresentation r).B 0 (directClass0 r x)) =
      ULift.up (ULift.up (Scalar.D.B 0 (liftedClass0 P x))) := by
  have h := ConcreteCategory.congr_hom ((directTrace r).B_naturality 0) (directClass0 r x)
  change (directTrace r).hMap 1 ((directPresentation r).B 0 (directClass0 r x)) =
    ((F ⋙ G).map (Scalar.D.B 0)) ((directTrace r).hcMap 0 (directClass0 r x)) at h
  rw [direct_trace_class0] at h
  exact h

private theorem direct_trace_S (r : ℕ) :
    (directTrace r).hcMap 0 ((directPresentation r).S 0 (directClass2 r)) =
      ULift.up (ULift.up fiveClass) := by
  have h := ConcreteCategory.congr_hom
    (ConnesSBIPresentation.map_S (F ⋙ G) (matrixPresentation r) 0) (directClass2 r)
  change (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hcMap 0
      ((directPresentation r).S 0 (directClass2 r)) =
    ((F ⋙ G).map ((matrixPresentation r).S 0))
      ((ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hcMap 2
        (directClass2 r)) at h
  rw [stage_coordinate2] at h
  have hs : (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G)
      (matrixPresentation r)).hom.hcMap 0 ((directPresentation r).S 0 (directClass2 r)) =
      ULift.up (ULift.up (matrixClass r five)) :=
    h.trans (congrArg (fun z => ULift.up (ULift.up z)) (matrix_S0_five r))
  change ((F ⋙ G).map ((traceSBI r).hcMap 0))
    ((ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hcMap 0
      ((directPresentation r).S 0 (directClass2 r))) = _
  rw [hs]
  exact congrArg (fun z => ULift.up (ULift.up z)) (trace_class0 r five)

private theorem direct_trace_I (r : ℕ) (x : P) :
    (directTrace r).hcMap 0 ((directPresentation r).I 0 (directOrdinaryClass0 r x)) =
      ULift.up (ULift.up (liftedClass0 P x)) := by
  have h := ConcreteCategory.congr_hom
    (ConnesSBIPresentation.map_I (F ⋙ G) (matrixPresentation r) 0) (directOrdinaryClass0 r x)
  change (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hcMap 0
      ((directPresentation r).I 0 (directOrdinaryClass0 r x)) =
    ((F ⋙ G).map ((matrixPresentation r).I 0))
      ((ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hMap 0
        (directOrdinaryClass0 r x)) at h
  rw [stage_coordinate_ordinary] at h
  have hi : (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G)
      (matrixPresentation r)).hom.hcMap 0
      ((directPresentation r).I 0 (directOrdinaryClass0 r x)) =
      ULift.up (ULift.up (matrixClass r x)) :=
    h.trans (congrArg (fun z => ULift.up (ULift.up z)) (matrix_I0_class r x))
  change ((F ⋙ G).map ((traceSBI r).hcMap 0))
    ((ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hcMap 0
      ((directPresentation r).I 0 (directOrdinaryClass0 r x))) = _
  rw [hi]
  exact congrArg (fun z => ULift.up (ULift.up z)) (trace_class0 r x)

private theorem boundary_X (r : ℕ) :
    boundaryDecoder r ((directPresentation r).B 0 (directClass0 r X)) = 1 := by
  unfold boundaryDecoder loweredBoundary
  simp only [LinearMap.comp_apply]
  rw [direct_trace_B]
  change (ordinaryDecode (Scalar.D.B 0 (liftedClass0 P X))).down = 1
  rw [B0_detects]
  simp [Scalar.X]

private theorem boundary_neg_X (r : ℕ) :
    boundaryDecoder r ((directPresentation r).B 0 (-directClass0 r X)) = 5 := by
  simp only [map_neg, boundary_X]
  decide

private theorem periodicity_five (r : ℕ) :
    polynomialDecoder r 0 ((directPresentation r).S 0 (directClass2 r)) = 5 := by
  unfold polynomialDecoder loweredPolynomial
  simp only [LinearMap.comp_apply]
  rw [direct_trace_S]
  change coefficient 0 (ULift.down ((liftedScalarDecode P).hom fiveClass)) = 5
  rw [lifted_scalar_decode_class]
  simp [Scalar.five, Scalar.coefficient]

private theorem inclusion_X (r : ℕ) :
    polynomialDecoder r 1 ((directPresentation r).I 0 (directOrdinaryClass0 r X)) = 1 := by
  unfold polynomialDecoder loweredPolynomial
  simp only [LinearMap.comp_apply]
  rw [direct_trace_I]
  change coefficient 1 (ULift.down ((liftedScalarDecode P).hom (liftedClass0 P X))) = 1
  rw [lifted_scalar_decode_class]
  simp [Scalar.X, Scalar.coefficient]

private abbrev sourceColimit := NatSBIDiagram.colimitDiagram sourceSBI
private abbrev cofinalSource := NatSBIDiagram.colimitDiagram (selector ⋙ sourceSBI)
private abbrev targetColimit := NatSBIDiagram.colimitDiagram directSBI
private abbrev cofinalTarget := NatSBIDiagram.colimitDiagram (selector ⋙ directSBI)
private abbrev sourceReindex := NatSBIDiagram.reindexIso sourceSBI selector
private abbrev targetReindex := NatSBIDiagram.reindexIso directSBI selector
private abbrev coefficientReindex :=
  ConnesSBIPresentation.mapReindexedSBIColimitIso (F ⋙ G) family selector
private abbrev originalTransport := ConnesSBIPresentation.mapSBIColimitIso (F ⋙ G) family

private def initialClass0 (x : P) : sourceColimit.HC 0 :=
  (NatSBIDiagram.ιColimit sourceSBI (0 : J)).hcMap 0 (matrixClass 1 x)
private def terminalClass0 (x : P) : sourceColimit.HC 0 :=
  (NatSBIDiagram.ιColimit sourceSBI last).hcMap 0 (matrixClass 2 x)
private def cofinalClass0 (x : P) : cofinalSource.HC 0 :=
  (NatSBIDiagram.ιColimit (selector ⋙ sourceSBI) (0 : I)).hcMap 0 (matrixClass 2 x)
private def targetClass0 (x : P) : targetColimit.HC 0 :=
  (NatSBIDiagram.ιColimit directSBI last).hcMap 0 (directClass0 2 x)
private def cofinalTargetClass0 (x : P) : cofinalTarget.HC 0 :=
  (NatSBIDiagram.ιColimit (selector ⋙ directSBI) (0 : I)).hcMap 0 (directClass0 2 x)
private def targetClass2 : targetColimit.HC 2 :=
  (NatSBIDiagram.ιColimit directSBI last).hcMap 2 (directClass2 2)
private def targetOrdinaryClass0 (x : P) : targetColimit.H 0 :=
  (NatSBIDiagram.ιColimit directSBI last).hMap 0 (directOrdinaryClass0 2 x)

private theorem initial_to_terminal (x : P) : initialClass0 x = terminalClass0 x := by
  have h := ConcreteCategory.congr_hom
    (colimit.w (sourceSBI ⋙ NatSBIDiagram.evalHC 0)
      (homOfLE (by decide : (0 : J) ≤ 1))) (matrixClass 1 x)
  change (NatSBIDiagram.ιColimit sourceSBI last).hcMap 0
      ((sourceSBI.map (homOfLE (by decide : (0 : J) ≤ 1))).hcMap 0 (matrixClass 1 x)) =
    initialClass0 x at h
  rw [stage_map_class] at h
  exact h.symm

private theorem source_reindex_class0 (x : P) :
    sourceReindex.hom.hcMap 0 (cofinalClass0 x) = terminalClass0 x := by
  have h := congrArg (fun φ => φ.hcMap 0)
    (NatSBIDiagram.ι_reindex_iso_hom sourceSBI selector (0 : I))
  exact ConcreteCategory.congr_hom h (matrixClass 2 x)

private theorem target_reindex_class0 (x : P) :
    targetReindex.hom.hcMap 0 (cofinalTargetClass0 x) = targetClass0 x := by
  have h := congrArg (fun φ => φ.hcMap 0)
    (NatSBIDiagram.ι_reindex_iso_hom directSBI selector (0 : I))
  exact ConcreteCategory.congr_hom h (directClass0 2 x)

private theorem stage_inverse_coordinate0 (r : ℕ) (x : P) :
    (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).inv.hcMap 0
      (ULift.up (ULift.up (matrixClass r x))) = directClass0 r x := by
  let e := (NatSBIDiagram.evalHC 0).mapIso
    (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r))
  have h := ConcreteCategory.congr_hom e.hom_inv_id (directClass0 r x)
  change (ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).inv.hcMap 0
    ((ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation r)).hom.hcMap 0
      (directClass0 r x)) = directClass0 r x at h
  rw [stage_coordinate0] at h
  exact h

private theorem cofinal_transport_class0 (x : P) :
    coefficientReindex.hom.hcMap 0 (ULift.up (ULift.up (cofinalClass0 x))) =
      cofinalTargetClass0 x := by
  have hm := congrArg (fun φ => φ.hcMap 0)
    (ConnesSBIPresentation.map_ι_reindexed_sbi_colimit_iso
      (F ⋙ G) family selector (0 : I))
  have h := ConcreteCategory.congr_hom hm (ULift.up (ULift.up (matrixClass 2 x)))
  change coefficientReindex.hom.hcMap 0 (ULift.up (ULift.up (cofinalClass0 x))) =
    (NatSBIDiagram.ιColimit (selector ⋙ directSBI) (0 : I)).hcMap 0
      ((ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation 2)).inv.hcMap 0
        (ULift.up (ULift.up (matrixClass 2 x)))) at h
  rw [stage_inverse_coordinate0] at h
  exact h

private theorem original_transport_class0 (x : P) :
    originalTransport.hom.hcMap 0 (ULift.up (ULift.up (terminalClass0 x))) =
      targetClass0 x := by
  have hm := congrArg (fun φ => φ.hcMap 0)
    (ConnesSBIPresentation.map_ι_sbi_colimit_iso (F ⋙ G) family last)
  have h := ConcreteCategory.congr_hom hm (ULift.up (ULift.up (matrixClass 2 x)))
  change originalTransport.hom.hcMap 0 (ULift.up (ULift.up (terminalClass0 x))) =
    (NatSBIDiagram.ιColimit directSBI last).hcMap 0
      ((ConnesSBIPresentation.sbiMapFunctorIso (F ⋙ G) (matrixPresentation 2)).inv.hcMap 0
        (ULift.up (ULift.up (matrixClass 2 x)))) at h
  rw [stage_inverse_coordinate0] at h
  exact h

private def targetCone : Cocone directSBI where
  pt := (NatSBIDiagram.mapFunctor (F ⋙ G)).obj Scalar.D.sbiDiagram
  ι := (coconeOfDiagramTerminal lastTerminal directSBI).ι ≫
    (Functor.const J).map (directTrace 2)

private def targetLift : targetColimit ⟶ targetCone.pt :=
  NatSBIDiagram.colimitFunctor.map targetCone.ι ≫
    (NatSBIDiagram.constantColimitIso (J := J) targetCone.pt).hom

private theorem targetLift_last : NatSBIDiagram.ιColimit directSBI last ≫ targetLift =
    directTrace 2 := by
  rw [targetLift, NatSBIDiagram.ι_colimit_map_assoc,
    NatSBIDiagram.ι_constant_colimit_iso, Category.comp_id]
  change directSBI.map (lastTerminal.from last) ≫ directTrace 2 = directTrace 2
  have h : lastTerminal.from last = 𝟙 last := Subsingleton.elim _ _
  rw [h, Functor.map_id, Category.id_comp]

private def colimitBoundaryDecoder : targetColimit.H 1 →ₗ[k] ZMod 6 :=
  loweredBoundary.comp (targetLift.hMap 1).hom

private def colimitPolynomialDecoder (n : ℕ) : targetColimit.HC 0 →ₗ[k] ZMod 6 :=
  (loweredPolynomial n).comp (targetLift.hcMap 0).hom

private theorem target_B_value :
    colimitBoundaryDecoder (targetColimit.B 0 (targetClass0 X)) = 1 := by
  have hi := (NatSBIDiagram.ιColimit directSBI last).B_naturality 0
  have hc := congrArg (fun φ => φ.hMap 1) targetLift_last
  have hv : targetLift.hMap 1 (targetColimit.B 0 (targetClass0 X)) =
      (directTrace 2).hMap 1 ((directPresentation 2).B 0 (directClass0 2 X)) := by
    have h := ConcreteCategory.congr_hom hi (directClass0 2 X)
    change (NatSBIDiagram.ιColimit directSBI last).hMap 1
        ((directPresentation 2).B 0 (directClass0 2 X)) =
      targetColimit.B 0 (targetClass0 X) at h
    rw [← h]
    exact ConcreteCategory.congr_hom hc ((directPresentation 2).B 0 (directClass0 2 X))
  change loweredBoundary (targetLift.hMap 1 (targetColimit.B 0 (targetClass0 X))) = 1
  rw [hv]
  exact boundary_X 2

private theorem target_S_value :
    colimitPolynomialDecoder 0 (targetColimit.S 0 targetClass2) = 5 := by
  have hi := (NatSBIDiagram.ιColimit directSBI last).S_naturality 0
  have hc := congrArg (fun φ => φ.hcMap 0) targetLift_last
  have hv : targetLift.hcMap 0 (targetColimit.S 0 targetClass2) =
      (directTrace 2).hcMap 0 ((directPresentation 2).S 0 (directClass2 2)) := by
    have h := ConcreteCategory.congr_hom hi (directClass2 2)
    change (NatSBIDiagram.ιColimit directSBI last).hcMap 0
        ((directPresentation 2).S 0 (directClass2 2)) = targetColimit.S 0 targetClass2 at h
    rw [← h]
    exact ConcreteCategory.congr_hom hc ((directPresentation 2).S 0 (directClass2 2))
  change loweredPolynomial 0 (targetLift.hcMap 0 (targetColimit.S 0 targetClass2)) = 5
  rw [hv]
  exact periodicity_five 2

private theorem target_I_value :
    colimitPolynomialDecoder 1 (targetColimit.I 0 (targetOrdinaryClass0 X)) = 1 := by
  have hi := (NatSBIDiagram.ιColimit directSBI last).I_naturality 0
  have hc := congrArg (fun φ => φ.hcMap 0) targetLift_last
  have hv : targetLift.hcMap 0 (targetColimit.I 0 (targetOrdinaryClass0 X)) =
      (directTrace 2).hcMap 0 ((directPresentation 2).I 0 (directOrdinaryClass0 2 X)) := by
    have h := ConcreteCategory.congr_hom hi (directOrdinaryClass0 2 X)
    change (NatSBIDiagram.ιColimit directSBI last).hcMap 0
        ((directPresentation 2).I 0 (directOrdinaryClass0 2 X)) =
      targetColimit.I 0 (targetOrdinaryClass0 X) at h
    rw [← h]
    exact ConcreteCategory.congr_hom hc ((directPresentation 2).I 0 (directOrdinaryClass0 2 X))
  change loweredPolynomial 1 (targetLift.hcMap 0 (targetColimit.I 0 (targetOrdinaryClass0 X))) = 1
  rw [hv]
  exact inclusion_X 2

private def identityClass0 (r : ℕ) (x : P) :
    ((ConnesSBIPresentation.mapFunctor (𝟭 C)).obj (matrixPresentation r)).HC 0 :=
  (sourceClassMap (matrixTotal r) 0 (matrixPoint r x) (cycle0 _ _)).hom basisOne

private theorem identityClass_coordinate (r : ℕ) (x : P) :
    (ConnesSBIPresentation.sbiMapFunctorIdIso (matrixPresentation r)).hom.hcMap 0
      (identityClass0 r x) = matrixClass r x := by
  have h := HomologicalComplex.mapCycleClass_homologyIso (𝟭 C) (matrixTotal r)
    0 (c.next 0) rfl (pointMap (matrixPoint r x))
    (pointMap_cycle (matrixTotal r) 0 (matrixPoint r x) (cycle0 _ _))
  have hv := ConcreteCategory.congr_hom h basisOne
  change (ConnesSBIPresentation.sbiMapFunctorIdIso (matrixPresentation r)).hom.hcMap 0
      (identityClass0 r x) =
    (sourceClassMap (matrixTotal r) 0 (matrixPoint r x) (cycle0 _ _)).hom basisOne at hv
  exact hv.trans (sourceClassMap_one (matrixTotal r) 0 (matrixPoint r x) (cycle0 _ _))

example : sizeDiagram.obj (0 : J) = 1 ∧ sizeDiagram.obj (1 : J) = 2 := ⟨rfl, rfl⟩

example : inclusion (1 : matrix 1) ≠ (1 : matrix 2) := by
  intro h
  have hv := congrArg (fun X => X (2 : Fin 3) 2) h
  simpa [inclusion, Matrix.zeroExtend] using hv

example : selector.obj (0 : I) = (1 : J) := rfl

example : (T.sc 2).g fiveCyclePoint = 0 := five_cycle

example : (ordinaryDecode (Scalar.D.B 0 polynomialClass)).down = (1 : ZMod 6) := by
  rw [B0_detects]
  simp [Scalar.X]

example : (ordinaryDecode (Scalar.D.B 0 (-polynomialClass))).down = (5 : ZMod 6) := by
  rw [map_neg, map_neg]
  change -(ordinaryDecode (Scalar.D.B 0 polynomialClass)).down = 5
  have hx : (ordinaryDecode (Scalar.D.B 0 polynomialClass)).down = (1 : ZMod 6) := by
    rw [B0_detects]
    simp [Scalar.X]
  rw [hx]
  decide

example : Scalar.D.S 0 fiveCycleClass = fiveClass := periodicity_five_class

example : (matrixPresentation 2).I 0 (matrixOrdinaryClass 2 X) = matrixClass 2 X :=
  matrix_I0_class 2 X

example : (compositionIso 2).hom.hcMap 0 (twiceClass0 2 X) = directClass0 2 X :=
  composition_class 2 0 (matrixPoint 2 X) (cycle0 _ _)

example : (compositionIso 2).inv.hcMap 0 (directClass0 2 X) = twiceClass0 2 X := by
  let e := (NatSBIDiagram.evalHC 0).mapIso (compositionIso 2)
  have h := ConcreteCategory.congr_hom e.hom_inv_id (twiceClass0 2 X)
  change (compositionIso 2).inv.hcMap 0
    ((compositionIso 2).hom.hcMap 0 (twiceClass0 2 X)) = twiceClass0 2 X at h
  rw [composition_class] at h
  exact h

example : (compositionIso 2).hom.hcMap 2 (twiceClass2 2) = directClass2 2 :=
  composition_class 2 2 (matrixFivePoint 2) (matrix_five_cycle 2)

example : (compositionIso 2).hom.hMap 0 (twiceOrdinaryClass0 2 X) = directOrdinaryClass0 2 X :=
  composition_ordinary_class 2 X

example : (ConnesSBIPresentation.sbiMapFunctorIdIso (matrixPresentation 2)).hom.hcMap 0
    (identityClass0 2 X) = matrixClass 2 X := identityClass_coordinate 2 X

example : boundaryDecoder 2 ((directPresentation 2).B 0
    ((compositionIso 2).hom.hcMap 0 (twiceClass0 2 X))) = (1 : ZMod 6) := by
  rw [composition_class]
  exact boundary_X 2

example : boundaryDecoder 2 ((directPresentation 2).B 0
    (-((compositionIso 2).hom.hcMap 0 (twiceClass0 2 X)))) = (5 : ZMod 6) := by
  rw [composition_class]
  exact boundary_neg_X 2

example : polynomialDecoder 2 0 ((directPresentation 2).S 0
    ((compositionIso 2).hom.hcMap 2 (twiceClass2 2))) = (5 : ZMod 6) := by
  rw [composition_class]
  exact periodicity_five 2

example : polynomialDecoder 2 1 ((directPresentation 2).I 0
    ((compositionIso 2).hom.hMap 0 (twiceOrdinaryClass0 2 X))) = (1 : ZMod 6) := by
  rw [composition_ordinary_class]
  exact inclusion_X 2

example : (directPresentation 2).B 0 (directClass0 2 X) ≠ 0 := by
  intro h
  have hv := boundary_X 2
  rw [h, map_zero] at hv
  exact (by decide : (0 : ZMod 6) ≠ 1) hv

example : (directPresentation 2).S 0 (directClass2 2) ≠ 0 := by
  intro h
  have hv := periodicity_five 2
  rw [h, map_zero] at hv
  exact (by decide : (0 : ZMod 6) ≠ 5) hv

example : (directPresentation 2).I 0 (directOrdinaryClass0 2 X) ≠ 0 := by
  intro h
  have hv := inclusion_X 2
  rw [h, map_zero] at hv
  exact (by decide : (0 : ZMod 6) ≠ 1) hv

example : initialClass0 X = terminalClass0 X := initial_to_terminal X

example : sourceReindex.hom.hcMap 0 (cofinalClass0 X) = terminalClass0 X :=
  source_reindex_class0 X

example : sourceReindex.inv.hcMap 0 (terminalClass0 X) = cofinalClass0 X := by
  let e := (NatSBIDiagram.evalHC 0).mapIso sourceReindex
  have h := ConcreteCategory.congr_hom e.hom_inv_id (cofinalClass0 X)
  change sourceReindex.inv.hcMap 0 (sourceReindex.hom.hcMap 0 (cofinalClass0 X)) =
    cofinalClass0 X at h
  rw [source_reindex_class0] at h
  exact h

example : coefficientReindex.hom.hcMap 0 (ULift.up (ULift.up (cofinalClass0 X))) =
    cofinalTargetClass0 X := cofinal_transport_class0 X

example : targetReindex.hom.hcMap 0 (cofinalTargetClass0 X) = targetClass0 X :=
  target_reindex_class0 X

example : targetReindex.hom.hcMap 0
    (coefficientReindex.hom.hcMap 0 (ULift.up (ULift.up (cofinalClass0 X)))) =
      originalTransport.hom.hcMap 0
        (((F ⋙ G).map (sourceReindex.hom.hcMap 0)).hom
          (ULift.up (ULift.up (cofinalClass0 X)))) := by
  have hm := congrArg (fun φ => φ.hcMap 0)
    (ConnesSBIPresentation.map_reindexed_sbi_colimit_iso_exchange
      (F ⋙ G) family selector)
  exact ConcreteCategory.congr_hom hm (ULift.up (ULift.up (cofinalClass0 X)))

example : targetReindex.hom.hcMap 0
    (coefficientReindex.hom.hcMap 0 (ULift.up (ULift.up (cofinalClass0 X)))) = targetClass0 X := by
  rw [cofinal_transport_class0, target_reindex_class0]

example : (NatSBIDiagram.reindexMap sourceSBI (𝟭 J)).hcMap 0 (initialClass0 X) =
    initialClass0 X := by
  rw [NatSBIDiagram.reindex_id]
  rfl

example : (NatSBIDiagram.reindexMap sourceSBI (𝟭 I ⋙ selector)).hcMap 0 (cofinalClass0 X) =
    sourceReindex.hom.hcMap 0 (cofinalClass0 X) := by
  have h := NatSBIDiagram.reindex_comp sourceSBI selector (𝟭 I)
  rw [NatSBIDiagram.reindex_id, Category.id_comp] at h
  rw [← h, NatSBIDiagram.reindex_iso_hom]

example : colimitBoundaryDecoder (targetColimit.B 0 (targetClass0 X)) = (1 : ZMod 6) :=
  target_B_value

example : colimitBoundaryDecoder (targetColimit.B 0 (-targetClass0 X)) = (5 : ZMod 6) := by
  simp only [map_neg, target_B_value]
  decide

example : colimitPolynomialDecoder 0 (targetColimit.S 0 targetClass2) = (5 : ZMod 6) :=
  target_S_value

example : colimitPolynomialDecoder 1 (targetColimit.I 0 (targetOrdinaryClass0 X)) =
    (1 : ZMod 6) := target_I_value

example : targetColimit.B 0 (targetClass0 X) ≠ 0 := by
  intro h
  have hv := target_B_value
  rw [h, map_zero] at hv
  exact (by decide : (0 : ZMod 6) ≠ 1) hv

example : targetColimit.S 0 targetClass2 ≠ 0 := by
  intro h
  have hv := target_S_value
  rw [h, map_zero] at hv
  exact (by decide : (0 : ZMod 6) ≠ 5) hv

example : targetColimit.I 0 (targetOrdinaryClass0 X) ≠ 0 := by
  intro h
  have hv := target_I_value
  rw [h, map_zero] at hv
  exact (by decide : (0 : ZMod 6) ≠ 1) hv

end Values

end ExactFunctorReindexValueTests
