/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.StableCyclicMorita
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Torsion matrix classes in an infinite cyclic colimit

The ground ring is ℤ. The algebra is Mat₂(ULift¹((ℤ/6)[X])), so neither a
characteristic-zero ground field nor flat coefficients are used. Raw degree-zero
matrix words enter the actual Nat-indexed colimit through its native stage
injections. An independently constructed scalar homology decoder detects their
constant coefficient 5 and their X coefficient 1. Both classes are nonzero and
are annihilated by multiplication by 6.

The client follows actual size-2 to size-3 padding, successor growth and
reindexing. Its coefficient map lowers the algebra-carrier world and sends X
to 2X; both routes through stable trace detect coefficient 2. Module carriers
remain at independent height 2. No point is selected from a comparison inverse.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open ModuleCat.Algebra.Hochschild.Matrix
open scoped TensorProduct BigOperators

namespace StableCyclicMoritaValueTests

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

private theorem totalClass_zero
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) [K.HasTotal c] :
    totalClass K 0 = 0 := by
  have hp : totalPoint K 0 = 0 := (K.ιTotal c 0 0 0 rfl).hom.map_zero
  change moduleCatCycleClass (K.total c) 0 (totalPoint K 0) _ = 0
  rw [hp]
  exact moduleCatCycleClass_zero _ _ _

private theorem totalClass_smul
    (K : HomologicalComplex₂ (ModuleCat.{w} k) c c) [K.HasTotal c] (r : k)
    (x : (K.X 0).X 0) : totalClass K (r • x) = r • totalClass K x := by
  have hp : totalPoint K (r • x) = r • totalPoint K x :=
    (K.ιTotal c 0 0 0 rfl).hom.map_smul r x
  change moduleCatCycleClass (K.total c) 0 (totalPoint K (r • x)) _ =
    r • moduleCatCycleClass (K.total c) 0 (totalPoint K x) _
  rw [hp]
  exact moduleCatCycleClass_smul _ _ r _ _

private theorem word0_smul (B : Type v) [Ring B] [Algebra k B] (r : k) (x : B) :
    word0 B (r • x) = r • word0 B x := by
  let e : TensorPower k 0 B := PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i)
  change ((TensorProduct.mk k B (TensorPower k 0 B)).flip e) (r • x) =
    r • ((TensorProduct.mk k B (TensorPower k 0 B)).flip e) x
  exact ((TensorProduct.mk k B (TensorPower k 0 B)).flip e).map_smul r x

private theorem lifted_class_smul (B : Type v) [Ring B] [Algebra k B] (r : k) (x : B) :
    liftedClass0 B (r • x) = r • liftedClass0 B x := by
  change totalClass (liftedBicomplex B) (ULift.up (word0 B (r • x))) = _
  rw [word0_smul]
  exact totalClass_smul (liftedBicomplex B) r (ULift.up (word0 B x))

private theorem lifted_class_zero (B : Type v) [Ring B] [Algebra k B] :
    liftedClass0 B 0 = 0 := by
  change totalClass (liftedBicomplex B) (ULift.up (word0 B 0)) = 0
  simp only [word0, zero_tmul]
  exact totalClass_zero (liftedBicomplex B)

private theorem map_word0 {B : Type v} {D : Type w}
    [Ring B] [Ring D] [Algebra k B] [Algebra k D] (f : B →ₗ[k] D) (x : B) :
    TensorPower.consLevelMap f 0 (word0 B x) = word0 D (f x) := by
  dsimp only [TensorPower.consLevelMap, word0]
  rw [TensorProduct.map_tmul, PiTensorProduct.map_tprod]
  apply congrArg (fun a : Fin 0 → D => f x ⊗ₜ[k] PiTensorProduct.tprod k a)
  funext i
  exact Fin.elim0 i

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

private abbrev P₀ := Polynomial (ZMod 6)
private abbrev P := ULift.{1} P₀
private abbrev A := Matrix (Fin 2) (Fin 2) P
private abbrev B := Matrix (Fin 2) (Fin 2) P₀

private def five : P := ULift.up 5
private def variableX : P := ULift.up Polynomial.X

private def stageClass (x : P) : (StableCyclicMorita.finiteComplexAt.{0, 1, 2} k A 1).homology 0 :=
  liftedClass0 (Matrix (Fin 2) (Fin 2) A) (Matrix.single 0 0 (Matrix.single 0 0 x))

private abbrev stages := (𝟭 ℕ) ⋙ StableCyclicMorita.finiteDiagramAt.{0, 1, 2} k A
private abbrev stable := StableCyclicMorita.stableComplexAt.{0, 1, 2} k A (𝟭 ℕ)

private def stableClass (x : P) : stable.homology 0 :=
  (homologyMap (colimit.ι stages 1) 0).hom (stageClass x)

private def stablePoint (x : P) : stable.X 0 :=
  ((colimit.ι stages 1).f 0).hom
    (totalPoint (liftedBicomplex (Matrix (Fin 2) (Fin 2) A))
      (ULift.up (word0 (Matrix (Fin 2) (Fin 2) A) (Matrix.single 0 0 (Matrix.single 0 0 x)))))

private theorem stable_class_is_raw_point (x : P) :
    stableClass x = moduleCatCycleClass stable 0 (stablePoint x) (cycle0 _ _) := by
  exact moduleCatCycleClass_naturality (colimit.ι stages 1) 0
    (totalPoint (liftedBicomplex (Matrix (Fin 2) (Fin 2) A))
      (ULift.up (word0 (Matrix (Fin 2) (Fin 2) A) (Matrix.single 0 0 (Matrix.single 0 0 x)))))
    (cycle0 _ _)

private def sourceDecodeAt (G : ℕ ⥤ ℕ) :
    (StableCyclicMorita.stableComplexAt.{0, 1, 2} k A G).homology 0 ⟶
      ModuleCat.of k (ULift.{2} P) :=
  (StableCyclicMorita.stableHomologyIsoAt.{0, 1, 2} k A G 0).hom ≫
    homologyMap (cyclicTotalTraceAtHeight.{0, 1, 2} k P 2) 0 ≫ liftedScalarDecode P

private abbrev stableDecode := sourceDecodeAt (𝟭 ℕ)

private theorem stable_decode_class (x : P) :
    stableDecode.hom (stableClass x) = ULift.up x := by
  have hs := ConcreteCategory.congr_hom
    (StableCyclicMorita.homology_ι_comp_stable_iso.{0, 1, 2} k A (𝟭 ℕ) 1 0) (stageClass x)
  change (StableCyclicMorita.stableHomologyIsoAt.{0, 1, 2} k A (𝟭 ℕ) 0).hom.hom
      (stableClass x) =
    (homologyMap (cyclicTotalTraceAtHeight.{0, 1, 2} k A 2) 0).hom (stageClass x) at hs
  change (liftedScalarDecode P).hom
    ((homologyMap (cyclicTotalTraceAtHeight.{0, 1, 2} k P 2) 0).hom
      ((StableCyclicMorita.stableHomologyIsoAt.{0, 1, 2} k A (𝟭 ℕ) 0).hom.hom
        (stableClass x))) = _
  rw [hs]
  change (liftedScalarDecode P).hom
    ((homologyMap (cyclicTotalTraceAtHeight.{0, 1, 2} k P 2) 0).hom
      ((homologyMap (cyclicTotalTraceAtHeight.{0, 1, 2} k A 2) 0).hom
        (liftedClass0 (Matrix (Fin 2) (Fin 2) A)
          (Matrix.single 0 0 (Matrix.single 0 0 x))))) = _
  rw [trace_lifted_class0, trace_lifted_class0, lifted_scalar_decode_class]

private theorem stable_class_six (x : P) : (6 : k) • stableClass x = 0 := by
  have hs := (homologyMap (colimit.ι stages 1) 0).hom.map_smul (6 : k) (stageClass x)
  change (homologyMap (colimit.ι stages 1) 0).hom ((6 : k) • stageClass x) =
    (6 : k) • stableClass x at hs
  have h6 : (6 : P) = 0 := by
    apply ULift.ext
    change Polynomial.C (6 : ZMod 6) = 0
    rw [CharP.cast_eq_zero]
    exact Polynomial.C.map_zero
  have he : ∀ y : P, (6 : k) • y = 0 := fun y => by
    simpa only [zsmul_eq_mul, Int.cast_ofNat, h6, zero_mul]
  have hm : (6 : k) • (Matrix.single 0 0 (Matrix.single 0 0 x) :
      Matrix (Fin 2) (Fin 2) A) = 0 := by
    ext i j p q
    exact he _
  have hz : (6 : k) • stageClass x = 0 := by
    have hr := lifted_class_smul (Matrix (Fin 2) (Fin 2) A) (6 : k)
      (Matrix.single 0 0 (Matrix.single 0 0 x))
    rw [hm, lifted_class_zero] at hr
    exact hr.symm
  rw [hz, map_zero] at hs
  exact hs.symm

private def successor : ℕ ⥤ ℕ where
  obj n := n + 1
  map h := homOfLE (Nat.succ_le_succ (leOfHom h))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def growth : 𝟭 ℕ ⟶ successor where
  app n := homOfLE (Nat.le_succ n)
  naturality _ := Subsingleton.elim _ _

private theorem source_decode_naturality {G G' : ℕ ⥤ ℕ} (τ : G ⟶ G')
    (x : (StableCyclicMorita.stableComplexAt.{0, 1, 2} k A G).homology 0) :
    (sourceDecodeAt G').hom
        ((homologyMap (StableCyclicMorita.stableMapAt.{0, 1, 2} k A τ) 0).hom x) =
      (sourceDecodeAt G).hom x := by
  have hn : homologyMap (StableCyclicMorita.stableMapAt.{0, 1, 2} k A τ) 0 ≫
      sourceDecodeAt G' = sourceDecodeAt G := by
    dsimp only [sourceDecodeAt]
    rw [← Category.assoc,
      StableCyclicMorita.stable_homology_iso_naturality]
  exact ConcreteCategory.congr_hom hn x

private abbrev grownStages := successor ⋙ StableCyclicMorita.finiteDiagramAt.{0, 1, 2} k A

private def grownClass (x : P) :
    (StableCyclicMorita.stableComplexAt.{0, 1, 2} k A successor).homology 0 :=
  (homologyMap (colimit.ι grownStages 0) 0).hom (stageClass x)

private theorem reindex_grown_class (x : P) :
    (homologyMap (StableCyclicMorita.stableReindexAt.{0, 1, 2} k A (𝟭 ℕ) successor) 0).hom
        (grownClass x) = stableClass x := by
  have hn : homologyMap (colimit.ι grownStages 0) 0 ≫
      homologyMap (StableCyclicMorita.stableReindexAt.{0, 1, 2} k A (𝟭 ℕ) successor) 0 =
      homologyMap (colimit.ι stages 1) 0 := by
    rw [← homologyMap_comp, StableCyclicMorita.ι_stable_reindex]
  exact ConcreteCategory.congr_hom hn (stageClass x)

private def paddedStageClass (x : P) :
    (StableCyclicMorita.finiteComplexAt.{0, 1, 2} k A 2).homology 0 :=
  liftedClass0 (Matrix (Fin 3) (Fin 3) A) (Matrix.single 0 0 (Matrix.single 0 0 x))

private theorem padding_single (x : A) :
    Matrix.zeroExtend (show 2 ≤ 3 by decide) (Matrix.single (0 : Fin 2) 0 x) =
      Matrix.single (0 : Fin 3) 0 x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.zeroExtend_apply, Matrix.single]

private theorem padding_stage_class (x : P) :
    (homologyMap (StableCyclicMorita.finiteTransitionAt.{0, 1, 2} k A
      (show 1 ≤ 2 by decide)) 0).hom (stageClass x) = paddedStageClass x := by
  let f := Matrix.zeroExtendAlgHom (k := k) (A := A) (show 2 ≤ 3 by decide)
  let U := ModuleCat.uliftFunctor.{2, 1} k
  let φ := ((U.mapHomologicalComplex c).mapHomologicalComplex c).map (cyclicBicomplexHom f)
  let y := ULift.up (word0 (Matrix (Fin 2) (Fin 2) A)
    (Matrix.single 0 0 (Matrix.single 0 0 x)))
  have h := totalClass_map φ y
  have he : ((φ.f 0).f 0).hom y =
      ULift.up (word0 (Matrix (Fin 3) (Fin 3) A)
        (Matrix.single 0 0 (Matrix.single 0 0 x))) := by
    change (U.map (((cyclicBicomplexHom f).f 0).f 0)).hom y = _
    rw [cyclicBicomplexHom_f_f]
    change ULift.up (TensorPower.consLevelMap (f : _ →ₗ[k] _) 0
      (word0 (Matrix (Fin 2) (Fin 2) A) (Matrix.single 0 0 (Matrix.single 0 0 x)))) = _
    rw [map_word0]
    change ULift.up (word0 (Matrix (Fin 3) (Fin 3) A)
      (Matrix.zeroExtend (show 2 ≤ 3 by decide)
        (Matrix.single (0 : Fin 2) 0 (Matrix.single 0 0 x)))) = _
    rw [padding_single]
  exact h.trans (congrArg (totalClass (liftedBicomplex (Matrix (Fin 3) (Fin 3) A))) he)

private def paddedStableClass (x : P) : stable.homology 0 :=
  (homologyMap (colimit.ι stages 2) 0).hom (paddedStageClass x)

private theorem padded_stable_class (x : P) : paddedStableClass x = stableClass x := by
  have h := congrArg (fun f => homologyMap f 0)
    (colimit.w stages (homOfLE (show 1 ≤ 2 by decide)))
  rw [homologyMap_comp] at h
  have hv := ConcreteCategory.congr_hom h (stageClass x)
  change (homologyMap (colimit.ι stages 2) 0).hom
      ((homologyMap (StableCyclicMorita.finiteTransitionAt.{0, 1, 2} k A
        (show 1 ≤ 2 by decide)) 0).hom (stageClass x)) = stableClass x at hv
  rw [padding_stage_class] at hv
  exact hv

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
private def coefficient : A →ₐ[k] B := φ.mapMatrix (m := Fin 2)

private theorem coefficient_X : φ variableX = 2 * Polynomial.X := by
  change (Polynomial.aeval (2 * Polynomial.X) : P₀ →ₐ[ZMod 6] P₀) Polynomial.X = _
  exact Polynomial.aeval_X _

private theorem coefficient_five : φ five = (5 : P₀) := by
  change doubleX 5 = 5
  norm_num

private theorem map_single2 {D : Type*} {E : Type*} [Ring D] [Ring E]
    [Algebra k D] [Algebra k E] (f : D →ₐ[k] E) (x : D) :
    (f.mapMatrix (m := Fin 2)) (Matrix.single (0 : Fin 2) 0 x) =
      Matrix.single (0 : Fin 2) 0 (f x) := by
  ext i j
  change f (Matrix.single (0 : Fin 2) 0 x i j) = Matrix.single (0 : Fin 2) 0 (f x) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

private theorem coefficient_lifted_class0 (D : Type 1) (E : Type)
    [Ring D] [Ring E] [Algebra k D] [Algebra k E] (f : D →ₐ[k] E) (x : D) :
    (homologyMap (StableCyclicMorita.coefficientMapAt.{0, 1, 2, 0} k D f) 0).hom
        (liftedClass0 D x) = liftedClass0 E (f x) := by
  let m := cyclicBicomplexMapAtHeight.{0, 1, 0, 2} f.toNonUnitalAlgHom
  let y := ULift.up (word0 D x)
  have h := totalClass_map m y
  have he : ((m.f 0).f 0).hom y = ULift.up (word0 E (f x)) := by
    rw [cyclicBicomplexMapAtHeight_f_f_up]
    exact congrArg ULift.up (map_word0 f.toLinearMap x)
  exact h.trans (congrArg (totalClass (liftedBicomplex E)) he)

private abbrev targetStages := (𝟭 ℕ) ⋙ StableCyclicMorita.finiteDiagramAt.{0, 0, 2} k B
private abbrev targetStable := StableCyclicMorita.stableComplexAt.{0, 0, 2} k B (𝟭 ℕ)

private def targetStageClass (x : P₀) :
    (StableCyclicMorita.finiteComplexAt.{0, 0, 2} k B 1).homology 0 :=
  liftedClass0 (Matrix (Fin 2) (Fin 2) B) (Matrix.single 0 0 (Matrix.single 0 0 x))

private def targetStableClass (x : P₀) : targetStable.homology 0 :=
  (homologyMap (colimit.ι targetStages 1) 0).hom (targetStageClass x)

private def targetDecodeAt (G : ℕ ⥤ ℕ) :
    (StableCyclicMorita.stableComplexAt.{0, 0, 2} k B G).homology 0 ⟶
      ModuleCat.of k (ULift.{2} P₀) :=
  (StableCyclicMorita.stableHomologyIsoAt.{0, 0, 2} k B G 0).hom ≫
    homologyMap (cyclicTotalTraceAtHeight.{0, 0, 2} k P₀ 2) 0 ≫ liftedScalarDecode P₀

private abbrev targetDecode := targetDecodeAt (𝟭 ℕ)

private theorem target_decode_class (x : P₀) :
    targetDecode.hom (targetStableClass x) = ULift.up x := by
  have hs := ConcreteCategory.congr_hom
    (StableCyclicMorita.homology_ι_comp_stable_iso.{0, 0, 2} k B (𝟭 ℕ) 1 0) (targetStageClass x)
  change (StableCyclicMorita.stableHomologyIsoAt.{0, 0, 2} k B (𝟭 ℕ) 0).hom.hom
      (targetStableClass x) =
    (homologyMap (cyclicTotalTraceAtHeight.{0, 0, 2} k B 2) 0).hom (targetStageClass x) at hs
  change (liftedScalarDecode P₀).hom
    ((homologyMap (cyclicTotalTraceAtHeight.{0, 0, 2} k P₀ 2) 0).hom
      ((StableCyclicMorita.stableHomologyIsoAt.{0, 0, 2} k B (𝟭 ℕ) 0).hom.hom
        (targetStableClass x))) = _
  rw [hs]
  change (liftedScalarDecode P₀).hom
    ((homologyMap (cyclicTotalTraceAtHeight.{0, 0, 2} k P₀ 2) 0).hom
      ((homologyMap (cyclicTotalTraceAtHeight.{0, 0, 2} k B 2) 0).hom
        (liftedClass0 (Matrix (Fin 2) (Fin 2) B)
          (Matrix.single 0 0 (Matrix.single 0 0 x))))) = _
  rw [trace_lifted_class0, trace_lifted_class0, lifted_scalar_decode_class]

private theorem coefficient_stage_class (x : P) :
    (homologyMap ((StableCyclicMorita.coefficientNatAt.{0, 1, 2, 0}
      k A coefficient).app 1) 0).hom
        (stageClass x) = targetStageClass (φ x) := by
  have h := coefficient_lifted_class0 (Matrix (Fin 2) (Fin 2) A)
    (Matrix (Fin 2) (Fin 2) B) (coefficient.mapMatrix (m := Fin 2))
      (Matrix.single 0 0 (Matrix.single 0 0 x))
  change _ = liftedClass0 (Matrix (Fin 2) (Fin 2) B)
    ((coefficient.mapMatrix (m := Fin 2)) (Matrix.single 0 0 (Matrix.single 0 0 x))) at h
  rw [map_single2] at h
  change _ = liftedClass0 (Matrix (Fin 2) (Fin 2) B)
    (Matrix.single 0 0 ((φ.mapMatrix (m := Fin 2)) (Matrix.single 0 0 x))) at h
  rw [map_single2] at h
  exact h

private theorem coefficient_stable_class (x : P) :
    (homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
      k A coefficient (𝟭 ℕ)) 0).hom (stableClass x) = targetStableClass (φ x) := by
  have h := congrArg (fun f => homologyMap f 0)
    (StableCyclicMorita.ι_stable_coefficient_map.{0, 1, 2, 0} k A coefficient (𝟭 ℕ) 1)
  rw [homologyMap_comp, homologyMap_comp] at h
  have hv := ConcreteCategory.congr_hom h (stageClass x)
  change (homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
        k A coefficient (𝟭 ℕ)) 0).hom (stableClass x) =
    (homologyMap (colimit.ι targetStages 1) 0).hom
      ((homologyMap ((StableCyclicMorita.coefficientNatAt.{0, 1, 2, 0}
        k A coefficient).app 1) 0).hom (stageClass x)) at hv
  rw [coefficient_stage_class] at hv
  exact hv

private def coefficientTraceRoute (x : P) : ULift.{2} P₀ :=
  (liftedScalarDecode P₀).hom
    ((homologyMap (cyclicTotalTraceAtHeight.{0, 0, 2} k P₀ 2) 0).hom
      ((homologyMap (StableCyclicMorita.coefficientMapAt.{0, 1, 2, 0}
        k A coefficient) 0).hom
        ((StableCyclicMorita.stableHomologyIsoAt.{0, 1, 2} k A (𝟭 ℕ) 0).hom.hom
          (stableClass x))))

private theorem coefficient_route_agreement (x : P) :
    targetDecode.hom
        ((homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
          k A coefficient (𝟭 ℕ)) 0).hom (stableClass x)) = coefficientTraceRoute x := by
  have h := ConcreteCategory.congr_hom
    (StableCyclicMorita.stable_homology_iso_coefficient_naturality.{0, 1, 2, 0}
      k A coefficient (𝟭 ℕ) 0) (stableClass x)
  exact congrArg (fun y => (liftedScalarDecode P₀).hom
    ((homologyMap (cyclicTotalTraceAtHeight.{0, 0, 2} k P₀ 2) 0).hom y)) h

private theorem target_decode_naturality {G G' : ℕ ⥤ ℕ} (τ : G ⟶ G')
    (x : (StableCyclicMorita.stableComplexAt.{0, 0, 2} k B G).homology 0) :
    (targetDecodeAt G').hom
        ((homologyMap (StableCyclicMorita.stableMapAt.{0, 0, 2} k B τ) 0).hom x) =
      (targetDecodeAt G).hom x := by
  have hn : homologyMap (StableCyclicMorita.stableMapAt.{0, 0, 2} k B τ) 0 ≫
      targetDecodeAt G' = targetDecodeAt G := by
    dsimp only [targetDecodeAt]
    rw [← Category.assoc,
      StableCyclicMorita.stable_homology_iso_naturality]
  exact ConcreteCategory.congr_hom hn x

private theorem raw_trace_class (x : P) :
    (StableCyclicMorita.stableHomologyIsoAt.{0, 1, 2} k A (𝟭 ℕ) 0).hom.hom
        (stableClass x) = liftedClass0 A (Matrix.single 0 0 x) := by
  have hs := ConcreteCategory.congr_hom
    (StableCyclicMorita.homology_ι_comp_stable_iso.{0, 1, 2} k A (𝟭 ℕ) 1 0) (stageClass x)
  exact hs.trans (trace_lifted_class0 A 2 0 (Matrix.single 0 0 x))

private theorem inverse_raw_class (x : P) :
    (StableCyclicMorita.stableHomologyIsoAt.{0, 1, 2} k A (𝟭 ℕ) 0).inv.hom
        (liftedClass0 A (Matrix.single 0 0 x)) = stableClass x := by
  let e := StableCyclicMorita.stableHomologyIsoAt.{0, 1, 2} k A (𝟭 ℕ) 0
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  have hi := ConcreteCategory.congr_hom e.inv_hom_id
    (liftedClass0 A (Matrix.single 0 0 x))
  exact hi.trans (raw_trace_class x).symm

private theorem five_class_nonzero : stableClass five ≠ 0 := by
  intro h
  have hd := congrArg (fun z : stable.homology 0 =>
    (stableDecode.hom z).down.down.coeff 0) h
  rw [stable_decode_class, map_zero] at hd
  norm_num [five] at hd

private theorem X_class_nonzero : stableClass variableX ≠ 0 := by
  intro h
  have hd := congrArg (fun z : stable.homology 0 =>
    (stableDecode.hom z).down.down.coeff 1) h
  rw [stable_decode_class, map_zero] at hd
  norm_num [variableX] at hd

private theorem coefficient_size_routes (x : P) :
    (homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
      k A coefficient successor) 0).hom
        ((homologyMap (StableCyclicMorita.stableMapAt.{0, 1, 2} k A growth) 0).hom
          (stableClass x)) =
      (homologyMap (StableCyclicMorita.stableMapAt.{0, 0, 2} k B growth) 0).hom
        ((homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
          k A coefficient (𝟭 ℕ)) 0).hom (stableClass x)) := by
  have h := congrArg (fun f => homologyMap f 0)
    (StableCyclicMorita.stable_size_coefficient_naturality.{0, 1, 2, 0}
      k A coefficient growth)
  rw [homologyMap_comp, homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h (stableClass x)

/-- The coefficient algebra is genuinely noncommutative. -/
example :
    ((Matrix.single (0 : Fin 2) 1 (1 : P) : A) * Matrix.single 1 0 1) 0 0 = 1 ∧
      ((Matrix.single (1 : Fin 2) 0 (1 : P) : A) * Matrix.single 0 1 1) 0 0 = 0 := by
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]

/-- The class is projected from an actual chain element entering through the colimit leg. -/
example : stableClass five = moduleCatCycleClass stable 0 (stablePoint five) (cycle0 _ _) :=
  stable_class_is_raw_point five

/-- The raw coefficient-five class is detected after the actual stable trace. -/
example : (stableDecode.hom (stableClass five)).down.down.coeff 0 = (5 : ZMod 6) := by
  rw [stable_decode_class]
  norm_num [five]

/-- An independently formed polynomial class has X coefficient one. -/
example : (stableDecode.hom (stableClass variableX)).down.down.coeff 1 = (1 : ZMod 6) := by
  rw [stable_decode_class]
  norm_num [variableX]

/-- Coefficient five gives a nonzero homology class in the infinite colimit. -/
example : stableClass five ≠ 0 := five_class_nonzero

/-- The polynomial generator also gives a nonzero homology class. -/
example : stableClass variableX ≠ 0 := X_class_nonzero

/-- The chain element itself is nonzero; homology detects its actual colimit injection. -/
example : stablePoint five ≠ 0 := by
  intro h
  apply five_class_nonzero
  rw [stable_class_is_raw_point, h]
  exact moduleCatCycleClass_zero _ _ _

/-- This nonzero integer-module homology class is annihilated by six. -/
example : (6 : k) • stableClass five = 0 := stable_class_six five

/-- The nonconstant polynomial class has the same genuine integer torsion. -/
example : (6 : k) • stableClass variableX = 0 := stable_class_six variableX

/-- Negating the input changes the coefficient-five trace coordinate to one in ℤ/6. -/
example : (stableDecode.hom (stableClass (-five))).down.down.coeff 0 = (1 : ZMod 6) := by
  rw [stable_decode_class]
  norm_num [five]

/-- The actual size-two to size-three transition reaches an independently formed padded class. -/
example :
    (homologyMap (StableCyclicMorita.finiteTransitionAt.{0, 1, 2} k A
      (show 1 ≤ 2 by decide)) 0).hom (stageClass five) = paddedStageClass five :=
  padding_stage_class five

/-- The two genuine stage legs identify the padded polynomial class in the colimit. -/
example : paddedStableClass variableX = stableClass variableX := padded_stable_class variableX

/-- Padding retains the nonzero coefficient-five trace coordinate. -/
example : (stableDecode.hom (paddedStableClass five)).down.down.coeff 0 = (5 : ZMod 6) := by
  rw [padded_stable_class, stable_decode_class]
  norm_num [five]

/-- Successor growth is tested on the actual nonzero raw colimit class. -/
example :
    ((sourceDecodeAt successor).hom
      ((homologyMap (StableCyclicMorita.stableMapAt.{0, 1, 2} k A growth) 0).hom
        (stableClass five))).down.down.coeff 0 = (5 : ZMod 6) := by
  rw [source_decode_naturality, stable_decode_class]
  norm_num [five]

/-- Native reindexing carries an independently projected successor-stage class to the same class. -/
example :
    (homologyMap (StableCyclicMorita.stableReindexAt.{0, 1, 2} k A (𝟭 ℕ) successor) 0).hom
      (grownClass variableX) = stableClass variableX :=
  reindex_grown_class variableX

/-- The inverse comparison is evaluated on a pre-existing raw class, not used to choose one. -/
example :
    (StableCyclicMorita.stableHomologyIsoAt.{0, 1, 2} k A (𝟭 ℕ) 0).inv.hom
      (liftedClass0 A (Matrix.single 0 0 five)) = stableClass five :=
  inverse_raw_class five

/-- The actual Type-one to Type-zero coefficient map sends X to twice X in the target colimit. -/
example :
    (homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
      k A coefficient (𝟭 ℕ)) 0).hom (stableClass variableX) =
        targetStableClass (2 * Polynomial.X) := by
  rw [coefficient_stable_class, coefficient_X]

/-- The coefficient-first route has X coefficient two. -/
example :
    (targetDecode.hom
      ((homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
        k A coefficient (𝟭 ℕ)) 0).hom (stableClass variableX))).down.coeff 1 = (2 : ZMod 6) := by
  rw [coefficient_stable_class, target_decode_class, coefficient_X]
  norm_num

/-- The trace-first route gives the same nonidentity coefficient two. -/
example : (coefficientTraceRoute variableX).down.coeff 1 = (2 : ZMod 6) := by
  rw [← coefficient_route_agreement, coefficient_stable_class, target_decode_class, coefficient_X]
  norm_num

/-- World-lowering coefficient transport retains a nonzero polynomial homology class. -/
example :
    (homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
      k A coefficient (𝟭 ℕ)) 0).hom (stableClass variableX) ≠ 0 := by
  intro h
  have hd := congrArg (fun z : targetStable.homology 0 =>
    (targetDecode.hom z).down.coeff 1) h
  rw [coefficient_stable_class, target_decode_class, coefficient_X, map_zero] at hd
  norm_num at hd

/-- The same actual coefficient map preserves the independent constant-five class. -/
example :
    (targetDecode.hom
      ((homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
        k A coefficient (𝟭 ℕ)) 0).hom (stableClass five))).down.coeff 0 = (5 : ZMod 6) := by
  rw [coefficient_stable_class, target_decode_class, coefficient_five]
  norm_num

/-- Size growth and the nonidentity coefficient map commute on the actual raw polynomial class. -/
example :
    (homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
      k A coefficient successor) 0).hom
        ((homologyMap (StableCyclicMorita.stableMapAt.{0, 1, 2} k A growth) 0).hom
          (stableClass variableX)) =
      (homologyMap (StableCyclicMorita.stableMapAt.{0, 0, 2} k B growth) 0).hom
        ((homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
          k A coefficient (𝟭 ℕ)) 0).hom (stableClass variableX)) :=
  coefficient_size_routes variableX

/-- Following the grown coefficient route still detects two at the target's independent height. -/
example :
    ((targetDecodeAt successor).hom
      ((homologyMap (StableCyclicMorita.stableCoefficientMapAt.{0, 1, 2, 0}
        k A coefficient successor) 0).hom
          ((homologyMap (StableCyclicMorita.stableMapAt.{0, 1, 2} k A growth) 0).hom
            (stableClass variableX)))).down.coeff 1 = (2 : ZMod 6) := by
  rw [coefficient_size_routes, target_decode_naturality,
    coefficient_stable_class, target_decode_class, coefficient_X]
  norm_num

/-- The comparison to actual lifted HC uses the canonical native height map on a raw class. -/
example :
    (StableCyclicMorita.stableCyclicHomologyIsoAt.{0, 1, 2} k A (𝟭 ℕ) 0).hom.hom
        (stableClass five) =
      (cyclicHomologyLiftIso.{2} k A 0).inv.hom
        (liftedClass0 A (Matrix.single 0 0 five)) := by
  rw [StableCyclicMorita.stable_cyclic_homology_iso_hom]
  change (cyclicHomologyLiftIso.{2} k A 0).inv.hom
      ((homologyMap (StableCyclicMorita.stableTraceAt.{0, 1, 2} k A (𝟭 ℕ)) 0).hom
        (stableClass five)) = _
  rw [← StableCyclicMorita.stable_homology_iso_hom, raw_trace_class]

end StableCyclicMoritaValueTests
