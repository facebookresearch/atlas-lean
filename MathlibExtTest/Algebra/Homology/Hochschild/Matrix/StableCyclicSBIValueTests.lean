/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.StableCyclicSBI
public import MathlibExt.Algebra.Homology.Hochschild.Matrix.Corner
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.Abel
meta import Lean.Elab.Tactic.Omega

/-!
# Polynomial and torsion matrix values in the stable SBI sequence

The ground ring is ℤ, the algebra has carrier ULift¹((ℤ/6)[X]), and the SBI complexes use
carrier height 2. Classes are constructed from actual tensor words and finite total cells,
then mapped through native stage injections. No point is chosen from a comparison inverse.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open ModuleCat.Algebra.Hochschild.Matrix
open scoped TensorProduct BigOperators

namespace StableCyclicSBIValueTests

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
  let U := ModuleCat.uliftFunctor.{2, v} k
  have hv : ((liftedBicomplex B).X 0).d 1 0 = 0 := by
    change U.map (((cyclicBicomplex k B).X 0).d 1 0) = 0
    rw [(scalar_edges_zero B).1]
    exact U.map_zero _ _
  have hh : ((liftedBicomplex B).d 1 0).f 0 = 0 := by
    change U.map (((cyclicBicomplex k B).d 1 0).f 0) = 0
    rw [(scalar_edges_zero B).2]
    exact U.map_zero _ _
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
private abbrev M := Matrix (Fin 2) (Fin 2) P
private abbrev U := ModuleCat.uliftFunctor.{2, 1} k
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

private theorem polynomial_decode :
    (liftedScalarDecode P).hom polynomialClass = ULift.up X :=
  lifted_scalar_decode_class P X

example : ((liftedScalarDecode P).hom polynomialClass).down.down.coeff 1 = 1 := by
  rw [polynomial_decode]
  simp [X]

example : polynomialClass ≠ 0 := by
  intro h
  have hv := polynomial_decode
  rw [h, map_zero] at hv
  have hc := congrArg (fun z : ULift.{2} P => z.down.down.coeff 1) hv
  norm_num [X] at hc

example : ((liftedScalarDecode P).hom fiveClass).down.down.coeff 0 = (5 : ZMod 6) := by
  rw [lifted_scalar_decode_class]
  simp [five]

example : derivativeWord (word1 1 X) = 1 := by
  rw [derivative_word]
  simp [X]

example : derivativeWord (word1 X 1) = 0 := by
  rw [derivative_word]
  simp [X]

private def lower : P →ₐ[k] P₀ where
  toFun := ULift.down
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def doubleX : P₀ →ₐ[k] P₀ :=
  (Polynomial.aeval (2 * Polynomial.X) : P₀ →ₐ[ZMod 6] P₀).restrictScalars k

private def φ : P →ₐ[k] P₀ := doubleX.comp lower

private theorem coefficient_X : φ X = (2 : P₀) * Polynomial.X :=
  Polynomial.aeval_X _

example : (φ X).coeff 1 = (2 : ZMod 6) := by
  rw [coefficient_X]
  simp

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
    K.d₂ c p (q + 1) n = U.map (signedVertical k P p q) ≫ K.ιTotal c p q n h := by
  rw [K.d₂_eq c p (show c.Rel (q + 1) q from rfl) n h]
  change (c.ε p) • (U.map (((cyclicBicomplex k P).X p).d (q + 1) q) ≫
      K.ιTotal c p q n h) =
    U.map ((c.ε p) • ((cyclicBicomplex k P).X p).d (q + 1) q) ≫ K.ιTotal c p q n h
  simp only [Units.smul_def, Functor.map_zsmul, Preadditive.zsmul_comp]

private theorem horizontal_zero_column (q : ℕ) :
    (K.d 1 0).f q = U.map (𝟙 (chainLevel k P P q) - cyclicMap k P q) := by
  change U.map (((cyclicBicomplex k P).d 1 0).f q) = _
  rw [cyclicBicomplex_horizontal]
  rfl

private theorem horizontal_one_column (q : ℕ) :
    (K.d 2 1).f q = U.map (normMap k P q) := by
  change U.map (((cyclicBicomplex k P).d 2 1).f q) = _
  rw [cyclicBicomplex_horizontal]
  simp only [if_neg (by decide : ¬ Even (1 : ℕ))]

private theorem cell02_d : K.ιTotal c 0 2 2 rfl ≫ T.d 2 1 =
    U.map ((bComplex k P).d 2 1) ≫ K.ιTotal c 0 1 1 rfl := by
  have hn : ¬ c.Rel 0 (c.next 0) := by rw [ChainComplex.next_nat_zero]; decide
  change K.ιTotal c 0 2 2 rfl ≫ (K.D₁ c 2 1 + K.D₂ c 2 1) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    K.d₁_eq_zero c 0 2 1 hn, vertical_piece 0 1 1 rfl,
    signedVertical_eq, if_pos (show Even (0 : ℕ) from ⟨0, rfl⟩), zero_add]

private theorem cell11_d : K.ιTotal c 1 1 2 rfl ≫ T.d 2 1 =
    U.map (𝟙 (chainLevel k P P 1) - cyclicMap k P 1) ≫ K.ιTotal c 0 1 1 rfl -
      U.map ((bPrimeComplex k P).d 1 0) ≫ K.ιTotal c 1 0 1 rfl := by
  change K.ιTotal c 1 1 2 rfl ≫ (K.D₁ c 2 1 + K.D₂ c 2 1) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    horizontal_piece 0 1 1 rfl, vertical_piece 1 0 1 rfl, horizontal_zero_column,
    signedVertical_eq, if_neg (by decide : ¬ Even (1 : ℕ)), U.map_neg]
  simp only [Preadditive.neg_comp, sub_eq_add_neg]

private theorem cell20_d : K.ιTotal c 2 0 2 rfl ≫ T.d 2 1 =
    U.map (normMap k P 0) ≫ K.ιTotal c 1 0 1 rfl := by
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
  rw [norm_zero, U.map_id] at h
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

example : (T.sc 2).g fiveCyclePoint = 0 := five_cycle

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
  let a := cyclicTwoColumnTailNatIso k k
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

example : D.S 0 fiveCycleClass = fiveClass := periodicity_five_class

example : ((liftedScalarDecode P).hom (D.S 0 fiveCycleClass)).down.down.coeff 0 =
    (5 : ZMod 6) := by
  rw [periodicity_five_class, lifted_scalar_decode_class]
  simp [five]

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
    K.partialTotalComponent_comp_partialTotalι, cell20_d, norm_zero, U.map_id,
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

example : (ordinaryDecode (D.B 0 polynomialClass)).down = (1 : ZMod 6) := by
  rw [B0_detects]
  simp [X]

example : D.B 0 polynomialClass ≠ 0 := by
  intro h
  have hv := B0_detects X
  rw [h, map_zero] at hv
  norm_num [X] at hv

example : (ordinaryDecode (D.B 0 (-polynomialClass))).down = (5 : ZMod 6) := by
  rw [map_neg, map_neg]
  have hv := B0_detects X
  change -(ordinaryDecode (D.B 0 polynomialClass)).down = (5 : ZMod 6)
  rw [hv]
  norm_num [X]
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

attribute [local instance] IsFiltered.isConnected

private instance : HasLimits (ModuleCat.{2} k) :=
  ModuleCat.hasLimitsOfSize.{2, 2, 2, 0}
private instance : HasLimitsOfSize.{0, 0} (ModuleCat.{2} k) :=
  ModuleCat.hasLimitsOfSize.{0, 0, 2, 0}
private instance : HasColimitsOfSize.{0, 0} (ModuleCat.{2} k) :=
  ModuleCat.hasColimitsOfSize.{0, 0, 2, 0}
private instance : AB5OfSize.{0, 0} (AddCommGrpCat.{2}) :=
  AB5OfSize_of_univLE AddCommGrpCat.{2}
private instance : HasExactColimitsOfShape ℕ (ModuleCat.{2} k) :=
  HasExactColimitsOfShape.domain_of_functor ℕ
    (forget₂ (ModuleCat.{2} k) (AddCommGrpCat.{2}))



private abbrev stable := StableCyclicSBI.stableSBIDiagramAt.{0, 1, 2} k P (𝟭 ℕ)
private abbrev cyclicStages := StableCyclicSBI.cyclicDiagramAt.{0, 1, 2} k P (𝟭 ℕ)
private abbrev stage := StableCyclicSBI.stageSBIDiagramMapAt.{0, 1, 2} k P (𝟭 ℕ) 1
private abbrev trace := StableCyclicSBI.traceSBIDiagramMapAt.{0, 1, 2} k P (𝟭 ℕ)

private def matrixStageClass (x : P) :
    ((StableCyclicSBI.finiteSBIDiagramAt.{0, 1, 2} k P).obj 1).HC 0 :=
  liftedClass0 M (Matrix.single (0 : Fin 2) 0 x)

private def stableClass (x : P) : stable.HC 0 :=
  (homologyMap (colimit.ι cyclicStages 1) 0).hom (matrixStageClass x)

private def stablePoint (x : P) : (colimit cyclicStages).X 0 :=
  ((colimit.ι cyclicStages 1).f 0).hom
    (totalPoint (liftedBicomplex M) (ULift.up (word0 M (Matrix.single (0 : Fin 2) 0 x))))

private theorem stable_class_raw (x : P) : stableClass x =
    moduleCatCycleClass (colimit cyclicStages) 0 (stablePoint x) (cycle0 _ _) :=
  moduleCatCycleClass_naturality (colimit.ι cyclicStages 1) 0
    (totalPoint (liftedBicomplex M) (ULift.up (word0 M (Matrix.single (0 : Fin 2) 0 x))))
    (cycle0 _ _)

private theorem stage_class (x : P) : stage.hcMap 0 (matrixStageClass x) = stableClass x := by
  rw [StableCyclicSBI.stage_sbi_hcMap]
  rfl

private theorem trace_stable_class (x : P) : trace.hcMap 0 (stableClass x) = liftedClass0 P x := by
  have h := congrArg
    (fun f : (StableCyclicSBI.finiteSBIDiagramAt.{0, 1, 2} k P).obj 1 ⟶
        cyclicSBIDiagramAtHeight.{0, 1, 2} k P => f.hcMap 0)
    (StableCyclicSBI.stage_sbi_comp_trace.{0, 1, 2} k P (𝟭 ℕ) 1)
  have hm : stage.hcMap 0 ≫ trace.hcMap 0 =
      (StableCyclicSBI.finiteTraceSBIDiagramMapAt.{0, 1, 2} k P 1).hcMap 0 := by
    simpa only [CategoryTheory.NatSBIDiagram.comp_hcMap] using h
  have hv := ConcreteCategory.congr_hom hm (matrixStageClass x)
  change trace.hcMap 0 (stage.hcMap 0 (matrixStageClass x)) =
    (StableCyclicSBI.finiteTraceSBIDiagramMapAt.{0, 1, 2} k P 1).hcMap 0
      (matrixStageClass x) at hv
  rw [stage_class, StableCyclicSBI.finite_trace_sbi_hcMap] at hv
  exact hv.trans (trace_lifted_class0 P 2 (0 : Fin 2) x)

private theorem stable_B0_detects (x : P) :
    (ordinaryDecode (trace.hMap 1 (stable.B 0 (stableClass x)))).down = x.down.coeff 1 := by
  have h := ConcreteCategory.congr_hom
    (StableCyclicSBI.stable_trace_B.{0, 1, 2} k P (𝟭 ℕ) 0) (stableClass x)
  change trace.hMap 1 (stable.B 0 (stableClass x)) = D.B 0 (trace.hcMap 0 (stableClass x)) at h
  rw [trace_stable_class] at h
  exact (congrArg (fun z => (ordinaryDecode z).down) h).trans (B0_detects x)

example (n : ℕ) : ¬ Nonempty (IsTerminal n) := by
  rintro ⟨h⟩
  have hn : n + 1 ≤ n := leOfHom (h.from (n + 1))
  omega

example : stableClass X =
    moduleCatCycleClass (colimit cyclicStages) 0 (stablePoint X) (cycle0 _ _) :=
  stable_class_raw X

example : ((liftedScalarDecode P).hom (trace.hcMap 0 (stableClass X))).down.down.coeff 1 =
    (1 : ZMod 6) := by
  rw [trace_stable_class, lifted_scalar_decode_class]
  simp [X]

example : (ordinaryDecode (trace.hMap 1 (stable.B 0 (stableClass X)))).down =
    (1 : ZMod 6) := by
  rw [stable_B0_detects]
  simp [X]

example : stable.B 0 (stableClass X) ≠ 0 := by
  intro h
  have hv := stable_B0_detects X
  rw [h, map_zero, map_zero] at hv
  norm_num [X] at hv

example : (ordinaryDecode (trace.hMap 1 (stable.B 0 (-stableClass X)))).down =
    (5 : ZMod 6) := by
  rw [map_neg, map_neg, map_neg]
  change -(ordinaryDecode (trace.hMap 1 (stable.B 0 (stableClass X)))).down = (5 : ZMod 6)
  rw [stable_B0_detects]
  norm_num [X]

private abbrev corner := cornerAlgHom k P (Fin 2) (0 : Fin 2)
private abbrev matrixK := cyclicBicomplexAtHeight.{0, 1, 2} k M
private abbrev matrixT := matrixK.total c
private abbrev cornerTotal := cyclicTotalMapAtHeight.{0, 1, 1, 2} corner
private abbrev cornerSBI := cyclicSBIDiagramMapAtHeight.{0, 1, 2, 1} k P corner

private def matrixFivePoint : matrixT.X 2 := cornerTotal.f 2 fiveCyclePoint

private theorem matrix_five_cycle : (matrixT.sc 2).g matrixFivePoint = 0 := by
  have h := ConcreteCategory.congr_hom (cornerTotal.comm 2 1) fiveCyclePoint
  change matrixT.d 2 1 (cornerTotal.f 2 fiveCyclePoint) =
    cornerTotal.f 1 (T.d 2 1 fiveCyclePoint) at h
  change matrixT.d 2 (c.next 2) matrixFivePoint = 0
  rw [ChainComplex.next_nat_succ 1]
  have hf : T.d 2 1 fiveCyclePoint = 0 := by
    have hf := five_cycle
    change T.d 2 (c.next 2) fiveCyclePoint = 0 at hf
    rw [ChainComplex.next_nat_succ 1] at hf
    exact hf
  exact h.trans (by rw [hf, map_zero])

private def matrixFiveClass : matrixT.homology 2 :=
  moduleCatCycleClass matrixT 2 matrixFivePoint matrix_five_cycle

private theorem corner_five_class : cornerSBI.hcMap 2 fiveCycleClass = matrixFiveClass := by
  change homologyMap cornerTotal 2 (moduleCatCycleClass T 2 fiveCyclePoint five_cycle) = _
  exact moduleCatCycleClass_naturality cornerTotal 2 fiveCyclePoint five_cycle

private theorem corner_class0 (x : P) : cornerSBI.hcMap 0 (liftedClass0 P x) =
    matrixStageClass x := by
  let ψ := cyclicBicomplexMapAtHeight.{0, 1, 1, 2} corner
  have h := totalClass_map ψ (ULift.up (word0 P x))
  have he : ((ψ.f 0).f 0).hom (ULift.up (word0 P x)) =
      ULift.up (word0 M (Matrix.single (0 : Fin 2) 0 x)) := by
    rw [cyclicBicomplexMapAtHeight_f_f_up]
    congr 1
    simp only [TensorPower.consLevelMap, word0, TensorProduct.map_tmul,
      PiTensorProduct.map_tprod, cornerAlgHom_apply]
    rfl
  exact h.trans (congrArg (totalClass (liftedBicomplex M)) he)

private def stableFiveClass : stable.HC 2 :=
  homologyMap (colimit.ι cyclicStages 1) 2 matrixFiveClass

private theorem stage_five_class : stage.hcMap 2 matrixFiveClass = stableFiveClass := by
  rw [StableCyclicSBI.stage_sbi_hcMap]
  rfl

private theorem matrix_periodicity_five :
    ((StableCyclicSBI.finiteSBIDiagramAt.{0, 1, 2} k P).obj 1).S 0 matrixFiveClass =
      matrixStageClass five := by
  have h := ConcreteCategory.congr_hom (cornerSBI.S_naturality 0) fiveCycleClass
  change cornerSBI.hcMap 0 (D.S 0 fiveCycleClass) =
    ((StableCyclicSBI.finiteSBIDiagramAt.{0, 1, 2} k P).obj 1).S 0
      (cornerSBI.hcMap 2 fiveCycleClass) at h
  rw [periodicity_five_class, corner_five_class, corner_class0] at h
  exact h.symm

private theorem stable_periodicity_five : stable.S 0 stableFiveClass = stableClass five := by
  have h := ConcreteCategory.congr_hom (stage.S_naturality 0) matrixFiveClass
  change stage.hcMap 0
      (((StableCyclicSBI.finiteSBIDiagramAt.{0, 1, 2} k P).obj 1).S 0 matrixFiveClass) =
    stable.S 0 (stage.hcMap 2 matrixFiveClass) at h
  rw [matrix_periodicity_five, stage_class, stage_five_class] at h
  exact h.symm

example : (matrixT.sc 2).g matrixFivePoint = 0 := matrix_five_cycle

example : stable.S 0 stableFiveClass = stableClass five := stable_periodicity_five

example : ((liftedScalarDecode P).hom
    (trace.hcMap 0 (stable.S 0 stableFiveClass))).down.down.coeff 0 = (5 : ZMod 6) := by
  rw [stable_periodicity_five, trace_stable_class, lifted_scalar_decode_class]
  simp [five]

private theorem six_P (x : P) : (6 : k) • x = 0 := by
  have h6 : (6 : P) = 0 := by
    apply ULift.ext
    change Polynomial.C (6 : ZMod 6) = 0
    norm_num
  simpa only [zsmul_eq_mul, Int.cast_ofNat, h6, zero_mul]

private theorem six_matrix_unit : (6 : k) • (Matrix.single (0 : Fin 2) 0 (1 : P) : M) = 0 := by
  ext i j
  exact six_P _

private theorem matrix_unit_ne_zero : (Matrix.single (0 : Fin 2) 0 (1 : P) : M) ≠ 0 := by
  intro h
  have hv := congrArg (fun m : M => (m 0 0).down.coeff 0) h
  norm_num [Matrix.single] at hv

example : ¬ Module.Flat k M := by
  intro h
  letI : Module.Flat k M := h
  have hz : (Matrix.single (0 : Fin 2) 0 (1 : P) : M) = 0 :=
    (smul_eq_zero_iff_right (by norm_num : (6 : k) ≠ 0)).mp six_matrix_unit
  exact matrix_unit_ne_zero hz
private theorem map_word0 {B : Type v} {D : Type w}
    [Ring B] [Ring D] [Algebra k B] [Algebra k D] (f : B →ₗ[k] D) (x : B) :
    TensorPower.consLevelMap f 0 (word0 B x) = word0 D (f x) := by
  dsimp only [TensorPower.consLevelMap, word0]
  rw [TensorProduct.map_tmul, PiTensorProduct.map_tprod]
  apply congrArg (fun a : Fin 0 → D => f x ⊗ₜ[k] PiTensorProduct.tprod k a)
  funext i
  exact Fin.elim0 i


private abbrev targetStable := StableCyclicSBI.stableSBIDiagramAt.{0, 0, 2} k P₀ (𝟭 ℕ)
private abbrev targetTrace := StableCyclicSBI.traceSBIDiagramMapAt.{0, 0, 2} k P₀ (𝟭 ℕ)
private abbrev coefficientSBI :=
  StableCyclicSBI.coefficientSBIDiagramMapAt.{0, 1, 2, 0} k P φ (𝟭 ℕ)
private abbrev scalarCoefficientSBI :=
  cyclicSBIDiagramMapAtHeight.{0, 1, 2, 0} k P φ.toNonUnitalAlgHom

private theorem coefficient_class0 (x : P) : scalarCoefficientSBI.hcMap 0
    (liftedClass0 P x) = liftedClass0 P₀ (φ x) := by
  let ψ := cyclicBicomplexMapAtHeight.{0, 1, 0, 2} φ.toNonUnitalAlgHom
  change homologyMap (HomologicalComplex₂.total.map ψ c) 0 (liftedClass0 P x) = _
  have h := totalClass_map ψ (ULift.up (word0 P x))
  have he : ((ψ.f 0).f 0).hom (ULift.up (word0 P x)) = ULift.up (word0 P₀ (φ x)) := by
    rw [cyclicBicomplexMapAtHeight_f_f_up]
    exact congrArg ULift.up (map_word0 φ.toLinearMap x)
  exact h.trans (congrArg (totalClass (liftedBicomplex P₀)) he)

private theorem coefficient_trace_class (x : P) :
    targetTrace.hcMap 0 (coefficientSBI.hcMap 0 (stableClass x)) =
      liftedClass0 P₀ (φ x) := by
  have h := ConcreteCategory.congr_hom
    (StableCyclicSBI.coefficient_trace_hc_naturality.{0, 1, 2, 0} k P φ (𝟭 ℕ) 0)
      (stableClass x)
  change targetTrace.hcMap 0 (coefficientSBI.hcMap 0 (stableClass x)) =
    scalarCoefficientSBI.hcMap 0 (trace.hcMap 0 (stableClass x)) at h
  rw [trace_stable_class] at h
  exact h.trans (coefficient_class0 x)

private theorem coefficient_class_is_raw (x : P) : coefficientSBI.hcMap 0 (stableClass x) =
    moduleCatCycleClass (StableCyclicMorita.stableComplexAt.{0, 0, 2} k P₀ (𝟭 ℕ)) 0
      ((StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0} k P φ (𝟭 ℕ)).f 0
        (stablePoint x)) (cycle0 _ _) := by
  rw [StableCyclicSBI.coefficient_sbi_hcMap, stable_class_raw]
  exact moduleCatCycleClass_naturality
    (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0} k P φ (𝟭 ℕ))
    0 (stablePoint x) (cycle0 _ _)

example : ((liftedScalarDecode P₀).hom
    (targetTrace.hcMap 0 (coefficientSBI.hcMap 0 (stableClass X)))).down.coeff 1 =
      (2 : ZMod 6) := by
  rw [coefficient_trace_class, lifted_scalar_decode_class, coefficient_X]
  simp

example : ((liftedScalarDecode P₀).hom
    (targetTrace.hcMap 0 (coefficientSBI.hcMap 0 (-stableClass X)))).down.coeff 1 =
      (4 : ZMod 6) := by
  rw [map_neg, map_neg, map_neg]
  change -((liftedScalarDecode P₀).hom
    (targetTrace.hcMap 0 (coefficientSBI.hcMap 0 (stableClass X)))).down.coeff 1 = (4 : ZMod 6)
  rw [coefficient_trace_class, lifted_scalar_decode_class, coefficient_X]
  norm_num

example : coefficientSBI.hcMap 0 (stableClass X) ≠ 0 := by
  intro h
  have hv := coefficient_trace_class X
  rw [h, map_zero] at hv
  have hd := congrArg (fun z => ((liftedScalarDecode P₀).hom z).down.coeff 1) hv
  rw [lifted_scalar_decode_class, coefficient_X] at hd
  norm_num at hd

example : ((liftedScalarDecode P₀).hom
    (targetTrace.hcMap 0 (coefficientSBI.hcMap 0 (stableClass X)))).down.coeff 1 ≠
      (1 : ZMod 6) := by
  rw [coefficient_trace_class, lifted_scalar_decode_class, coefficient_X]
  norm_num

example : coefficientSBI.hcMap 0 (stableClass X) =
    moduleCatCycleClass (StableCyclicMorita.stableComplexAt.{0, 0, 2} k P₀ (𝟭 ℕ)) 0
      ((StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0} k P φ (𝟭 ℕ)).f 0
        (stablePoint X)) (cycle0 _ _) := coefficient_class_is_raw X

example : coefficientSBI.hMap 1 (stable.B 0 (stableClass X)) =
    targetStable.B 0 (coefficientSBI.hcMap 0 (stableClass X)) :=
  (ConcreteCategory.congr_hom (coefficientSBI.B_naturality 0) (stableClass X)).symm

private abbrev matrixO := matrixK.partialTotal 1
private abbrev matrixD := cyclicConnesSBIPresentationAtHeight.{0, 1, 2} k M

private def matrixOrdinaryPoint (x : P) : matrixO.X 0 :=
  (matrixK.partialTotalComponent 1 0 0 0 rfl).hom
    (ULift.up (word0 M (Matrix.single (0 : Fin 2) 0 x)))

private def matrixOrdinaryClass (x : P) : matrixO.homology 0 :=
  moduleCatCycleClass matrixO 0 (matrixOrdinaryPoint x) (cycle0 _ _)

private theorem matrix_I0_map : matrixD.I 0 =
    homologyMap (matrixK.partialTotalι 1) 0 := by
  have h : (matrixD.hIso 0).hom = 𝟙 (matrixO.homology 0) := by
    change homologyMap (𝟙 matrixO) 0 = 𝟙 (matrixO.homology 0)
    exact HomologicalComplex.homologyMap_id matrixO 0
  change (matrixD.hIso 0).hom ≫ homologyMap (matrixK.partialTotalι 1) 0 = _
  exact (congrArg (fun f => f ≫ homologyMap (matrixK.partialTotalι 1) 0) h).trans
    (Category.id_comp _)

private theorem matrix_I0_class (x : P) : matrixD.I 0 (matrixOrdinaryClass x) =
    matrixStageClass x := by
  rw [matrix_I0_map]
  have hp : (matrixK.partialTotalι 1).f 0 (matrixOrdinaryPoint x) =
      totalPoint (liftedBicomplex M)
        (ULift.up (word0 M (Matrix.single (0 : Fin 2) 0 x))) :=
    ConcreteCategory.congr_hom
      (matrixK.partialTotalComponent_comp_partialTotalι 1 0 0 0 rfl)
        (ULift.up (word0 M (Matrix.single (0 : Fin 2) 0 x)))
  have h := moduleCatCycleClass_naturality (matrixK.partialTotalι 1) 0
    (matrixOrdinaryPoint x) (cycle0 _ _)
  exact h.trans (congrArg (fun z : matrixT.X 0 =>
    moduleCatCycleClass matrixT 0 z (cycle0 _ _)) hp)

private def stableOrdinaryClass (x : P) : stable.H 0 := stage.hMap 0 (matrixOrdinaryClass x)

private theorem stable_I0_class (x : P) : stable.I 0 (stableOrdinaryClass x) = stableClass x := by
  have h := ConcreteCategory.congr_hom (stage.I_naturality 0) (matrixOrdinaryClass x)
  change stage.hcMap 0 (matrixD.I 0 (matrixOrdinaryClass x)) =
    stable.I 0 (stableOrdinaryClass x) at h
  rw [matrix_I0_class, stage_class] at h
  exact h.symm

example : stableOrdinaryClass X =
    homologyMap (colimit.ι (StableCyclicSBI.ordinaryDiagramAt.{0, 1, 2} k P (𝟭 ℕ)) 1) 0
      (matrixOrdinaryClass X) := by
  rw [stableOrdinaryClass, StableCyclicSBI.stage_sbi_hMap]

example : stable.I 0 (stableOrdinaryClass X) = stableClass X := stable_I0_class X

example : ((liftedScalarDecode P).hom
    (trace.hcMap 0 (stable.I 0 (stableOrdinaryClass X)))).down.down.coeff 1 =
      (1 : ZMod 6) := by
  rw [stable_I0_class, trace_stable_class, lifted_scalar_decode_class]
  simp [X]

private def matrixUnitWord (q : ℕ) : chainLevel k M M q :=
  (corner 1) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin q => corner 1)

private def matrixCell (p q n : ℕ) (h : p + q = n) : matrixT.X n :=
  (matrixK.ιTotal c p q n h).hom (ULift.up (matrixUnitWord q))

private theorem corner_cell_value (p q n : ℕ) (h : p + q = n) :
    cornerTotal.f n (cellPoint p q n h (unitWord q)) = matrixCell p q n h := by
  let ψ := cyclicBicomplexMapAtHeight.{0, 1, 1, 2} corner
  have hi := HomologicalComplex₂.ιTotal_map ψ p q n h
  have hv := ConcreteCategory.congr_hom hi (ULift.up (unitWord q))
  change cornerTotal.f n (cellPoint p q n h (unitWord q)) =
    (matrixK.ιTotal c p q n h).hom (((ψ.f p).f q).hom (ULift.up (unitWord q))) at hv
  have he : ((ψ.f p).f q).hom (ULift.up (unitWord q)) = ULift.up (matrixUnitWord q) := by
    rw [cyclicBicomplexMapAtHeight_f_f_up]
    congr 1
    simp only [TensorPower.consLevelMap, unitWord, matrixUnitWord,
      TensorProduct.map_tmul, PiTensorProduct.map_tprod]
    rfl
  exact hv.trans (congrArg (matrixK.ιTotal c p q n h).hom he)

example : matrixFivePoint = (5 : k) •
    (-(matrixCell 0 2 2 rfl + matrixCell 0 2 2 rfl) +
      matrixCell 1 1 2 rfl + matrixCell 2 0 2 rfl) := by
  rw [matrixFivePoint, fiveCyclePoint, map_smul, unitCyclePoint,
    map_add, map_add, map_neg, map_add,
    corner_cell_value, corner_cell_value, corner_cell_value]

private abbrev step : (1 : ℕ) ⟶ 2 := homOfLE (by decide : (1 : ℕ) ≤ 2)

private theorem cyclic_two_stage_legs :
    homologyMap (cyclicStages.map step) 0 ≫ homologyMap (colimit.ι cyclicStages 2) 0 =
      homologyMap (colimit.ι cyclicStages 1) 0 := by
  rw [← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f : cyclicStages.obj 1 ⟶ colimit cyclicStages =>
    homologyMap f 0) (colimit.w cyclicStages step)

example : homologyMap (colimit.ι cyclicStages 2) 0
    (homologyMap (cyclicStages.map step) 0 (matrixStageClass X)) = stableClass X :=
  ConcreteCategory.congr_hom cyclic_two_stage_legs (matrixStageClass X)

example : (ordinaryDecode (trace.hMap 1 (stable.B 0
    (homologyMap (colimit.ι cyclicStages 2) 0
      (homologyMap (cyclicStages.map step) 0 (matrixStageClass X)))))).down =
      (1 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom cyclic_two_stage_legs (matrixStageClass X)
  rw [h, stable_B0_detects]
  simp [X]

private abbrev targetStage :=
  StableCyclicSBI.stageSBIDiagramMapAt.{0, 0, 2} k P₀ (𝟭 ℕ) 1
private abbrev matrixCoefficientSBI := cyclicSBIDiagramMapAtHeight.{0, 1, 2, 0} k M
  (φ.mapMatrix (m := Fin 2)).toNonUnitalAlgHom

example : coefficientSBI.hcMap 0 (stage.hcMap 0 (matrixStageClass X)) =
    targetStage.hcMap 0 (matrixCoefficientSBI.hcMap 0 (matrixStageClass X)) := by
  have h := congrArg
    (fun f : (StableCyclicSBI.finiteSBIDiagramAt.{0, 1, 2} k P).obj 1 ⟶ targetStable =>
      f.hcMap 0)
    (StableCyclicSBI.stage_sbi_coefficient_map.{0, 1, 2, 0} k P φ (𝟭 ℕ) 1)
  have hm : stage.hcMap 0 ≫ coefficientSBI.hcMap 0 =
      matrixCoefficientSBI.hcMap 0 ≫ targetStage.hcMap 0 := by
    simpa only [CategoryTheory.NatSBIDiagram.comp_hcMap] using h
  exact ConcreteCategory.congr_hom hm (matrixStageClass X)

end StableCyclicSBIValueTests
