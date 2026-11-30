/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairing.Components

/-!
# Cycle products and the signed boundary relations

The component Leibniz law makes products of relative cocycles closed.
The left and right boundary relations show that the resulting cycle product
descends through both homology projections, with the cochain degree sign.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]


variable (F G H : EInt ⥤ CochainComplex C ℤ)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]


variable [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]

/-- Pairing two relative cocycles gives a relative cocycle. This follows from the proved
quotient Leibniz law, since both input differentials vanish on their cycle objects. -/
theorem intervalComponentProduct_cycles_d
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (((intervalComplex F a b hab).iCycles n ⊗ₘ (intervalComplex G c d hcd).iCycles m) ≫
        intervalComponentProduct F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n m k hnm) ≫
      (intervalComplex H s t hst).d k (k + 1) = 0 := by
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  have h1 : (K.iCycles n ⊗ₘ L.iCycles m) ≫
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) = 0 := by
    rw [tensorHom_comp_tensorHom, K.iCycles_d n (n + 1)]
    simp
  have h2 : (K.iCycles n ⊗ₘ L.iCycles m) ≫
      (𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) = 0 := by
    rw [tensorHom_comp_tensorHom, L.iCycles_d m (m + 1)]
    simp
  dsimp only [K, L] at h1 h2
  rw [Category.assoc, intervalComponentProduct_leibniz,
    Preadditive.comp_add, Preadditive.comp_zsmul]
  simp only [← Category.assoc, h1, h2, zero_comp, zero_add, smul_zero]

/-- The product on the two relative cycle objects, defined by the kernel universal property
of the output cycle object and the derived cocycle equation. -/
def intervalCyclesProduct
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (intervalComplex F a b hab).cycles n ⊗ (intervalComplex G c d hcd).cycles m ⟶
      (intervalComplex H s t hst).cycles k :=
  (intervalComplex H s t hst).liftCycles
    (((intervalComplex F a b hab).iCycles n ⊗ₘ (intervalComplex G c d hcd).iCycles m) ≫
      intervalComponentProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm)
    (k + 1) (by simp)
    (intervalComponentProduct_cycles_d F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm)

/-- Including the constructed output cycle recovers multiplication on the input cocycles. -/
@[reassoc]
theorem intervalCyclesProduct_i
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm ≫ (intervalComplex H s t hst).iCycles k =
      ((intervalComplex F a b hab).iCycles n ⊗ₘ (intervalComplex G c d hcd).iCycles m) ≫
        intervalComponentProduct F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n m k hnm :=
  (intervalComplex H s t hst).liftCycles_i _ _ (by simp) _

/-- Pairing a boundary in the first input with a cocycle gives the boundary of the product
of its preceding-degree representative with that cocycle. -/
theorem intervalCyclesProduct_left_boundary
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    ((intervalComplex F a b hab).toCycles (n - 1) n ⊗ₘ
        𝟙 ((intervalComplex G c d hcd).cycles m)) ≫
      intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm =
    (𝟙 ((intervalComplex F a b hab).X (n - 1)) ⊗ₘ
        (intervalComplex G c d hcd).iCycles m) ≫
      intervalComponentProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper (n - 1) m (k - 1) (by omega) ≫
      (intervalComplex H s t hst).toCycles (k - 1) k := by
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  let M := intervalComplex H s t hst
  let p (i j l : ℤ) (hij : i + j = l) :=
    intervalComponentProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper i j l hij
  have hLeib : p (n - 1) m (k - 1) (by omega) ≫ M.d (k - 1) k =
      (K.d (n - 1) n ⊗ₘ 𝟙 (L.X m)) ≫ p n m k hnm +
        ((n - 1).negOnePow : ℤ) •
          ((𝟙 (K.X (n - 1)) ⊗ₘ L.d m (m + 1)) ≫
            p (n - 1) (m + 1) k (by omega)) := by
    have aux (i j l l' : ℤ) (hij : i + 1 = j) (hll : l + 1 = l')
        (hil : i + m = l) :
        p i m l hil ≫ M.d l l' =
          (K.d i j ⊗ₘ 𝟙 (L.X m)) ≫ p j m l' (by omega) +
            (i.negOnePow : ℤ) •
              ((𝟙 (K.X i) ⊗ₘ L.d m (m + 1)) ≫ p i (m + 1) l' (by omega)) := by
      subst j
      subst l'
      exact intervalComponentProduct_leibniz F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper i m l hil
    exact aux (n - 1) n (k - 1) k (sub_add_cancel n 1) (sub_add_cancel k 1) (by omega)
  have hkill : (𝟙 (K.X (n - 1)) ⊗ₘ L.iCycles m) ≫
      (𝟙 (K.X (n - 1)) ⊗ₘ L.d m (m + 1)) = 0 := by
    rw [tensorHom_comp_tensorHom, L.iCycles_d m (m + 1)]
    simp
  have hEq := congrArg (fun q => (𝟙 (K.X (n - 1)) ⊗ₘ L.iCycles m) ≫ q) hLeib
  rw [Preadditive.comp_add, Preadditive.comp_zsmul] at hEq
  simp only [← Category.assoc, hkill, zero_comp, smul_zero, add_zero,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id] at hEq
  apply (cancel_mono (M.iCycles k)).1
  rw [Category.assoc, intervalCyclesProduct_i]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, K.toCycles_i,
    Category.id_comp, Category.comp_id]
  rw [Category.assoc, M.toCycles_i]
  simpa only [p, K, L, M, HomologicalComplex.toCycles_i] using hEq.symm

/-- The left input-boundary relation vanishes after projecting the constructed output cycle
to homology, because the preceding lemma identifies it with an output boundary. -/
theorem intervalCyclesProduct_left_homology_zero
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (((intervalComplex F a b hab).toCycles (n - 1) n ⊗ₘ
        𝟙 ((intervalComplex G c d hcd).cycles m)) ≫
      intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm) ≫
      (intervalComplex H s t hst).homologyπ k = 0 := by
  rw [intervalCyclesProduct_left_boundary]
  simp only [Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

/-- The product with a second-factor boundary, multiplied by the unit sign `(-1)^n`, is an
output boundary. This is the second summand of the proved quotient Leibniz rule. -/
theorem intervalCyclesProduct_right_boundary
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (n.negOnePow : ℤ) •
      (((𝟙 ((intervalComplex F a b hab).cycles n) ⊗ₘ
          (intervalComplex G c d hcd).toCycles (m - 1) m)) ≫
        intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
          hab hcd hst hleft hright hupper n m k hnm) =
    ((intervalComplex F a b hab).iCycles n ⊗ₘ
        𝟙 ((intervalComplex G c d hcd).X (m - 1))) ≫
      intervalComponentProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n (m - 1) (k - 1) (by omega) ≫
      (intervalComplex H s t hst).toCycles (k - 1) k := by
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  let M := intervalComplex H s t hst
  let p (i j l : ℤ) (hij : i + j = l) :=
    intervalComponentProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper i j l hij
  have hLeib : p n (m - 1) (k - 1) (by omega) ≫ M.d (k - 1) k =
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X (m - 1))) ≫ p (n + 1) (m - 1) k (by omega) +
        (n.negOnePow : ℤ) •
          ((𝟙 (K.X n) ⊗ₘ L.d (m - 1) m) ≫ p n m k hnm) := by
    have aux (j j' l l' : ℤ) (hjj : j + 1 = j') (hll : l + 1 = l')
        (hnj : n + j = l) :
        p n j l hnj ≫ M.d l l' =
          (K.d n (n + 1) ⊗ₘ 𝟙 (L.X j)) ≫ p (n + 1) j l' (by omega) +
            (n.negOnePow : ℤ) •
              ((𝟙 (K.X n) ⊗ₘ L.d j j') ≫ p n j' l' (by omega)) := by
      subst j'
      subst l'
      exact intervalComponentProduct_leibniz F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n j l hnj
    exact aux (m - 1) m (k - 1) k (sub_add_cancel m 1) (sub_add_cancel k 1) (by omega)
  have hkill : (K.iCycles n ⊗ₘ 𝟙 (L.X (m - 1))) ≫
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X (m - 1))) = 0 := by
    rw [tensorHom_comp_tensorHom, K.iCycles_d n (n + 1)]
    simp
  have hEq := congrArg (fun q => (K.iCycles n ⊗ₘ 𝟙 (L.X (m - 1))) ≫ q) hLeib
  rw [Preadditive.comp_add, Preadditive.comp_zsmul] at hEq
  simp only [← Category.assoc, hkill, zero_comp, zero_add,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id] at hEq
  apply (cancel_mono (M.iCycles k)).1
  rw [Preadditive.zsmul_comp, Category.assoc, intervalCyclesProduct_i]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, L.toCycles_i,
    Category.id_comp, Category.comp_id]
  rw [Category.assoc, M.toCycles_i]
  simpa only [p, K, L, M, HomologicalComplex.toCycles_i] using hEq.symm

/-- The second input-boundary relation vanishes in output homology. The unit sign can be
cancelled, so no torsion-freeness or flatness is required. -/
theorem intervalCyclesProduct_right_homology_zero
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (((𝟙 ((intervalComplex F a b hab).cycles n) ⊗ₘ
        (intervalComplex G c d hcd).toCycles (m - 1) m)) ≫
      intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm) ≫
      (intervalComplex H s t hst).homologyπ k = 0 := by
  have h := congrArg (fun q => q ≫ (intervalComplex H s t hst).homologyπ k)
    (intervalCyclesProduct_right_boundary F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm)
  rw [Preadditive.zsmul_comp] at h
  simp only [Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero] at h
  let z := (((𝟙 ((intervalComplex F a b hab).cycles n) ⊗ₘ
      (intervalComplex G c d hcd).toCycles (m - 1) m)) ≫
    intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm) ≫
    (intervalComplex H s t hst).homologyπ k
  have hUnit : n.negOnePow • z = 0 := by
    simpa only [z, Units.smul_def, Category.assoc] using h
  have hInv := congrArg (fun q => n.negOnePow⁻¹ • q) hUnit
  simpa only [inv_smul_smul, smul_zero] using hInv

/-- The two boundary-to-cycles relations jointly vanish under the product followed by output
homology projection. This is the relation needed for tensor homology descent. -/
theorem intervalCyclesProduct_homology_relation
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    coprod.desc
        ((intervalComplex F a b hab).toCycles (n - 1) n ▷
          (intervalComplex G c d hcd).cycles m)
        ((intervalComplex F a b hab).cycles n ◁
          (intervalComplex G c d hcd).toCycles (m - 1) m) ≫
      (intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm ≫
          (intervalComplex H s t hst).homologyπ k) = 0 := by
  apply coprod.hom_ext
  · simp only [← Category.assoc, coprod.inl_desc, comp_zero]
    simpa only [tensorHom_id] using
      intervalCyclesProduct_left_homology_zero F G H hMonoH μ hμ
        a b c d s t hab hcd hst hleft hright hupper n m k hnm
  · simp only [← Category.assoc, coprod.inr_desc, comp_zero]
    simpa only [id_tensorHom] using
      intervalCyclesProduct_right_homology_zero F G H hMonoH μ hμ
        a b c d s t hab hcd hst hleft hright hupper n m k hnm

/-- The cycle products commute with all endpoint maps, as a consequence of the quotient
component-product square and the kernel universal property of the output cycles. -/
theorem intervalCyclesProduct_naturality
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t a' b' c' d' s' t' : ℤ)
    (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hab' : a' ≤ b') (hcd' : c' ≤ d') (hst' : s' ≤ t')
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (hleft' : a' + d' ≤ s') (hright' : b' + c' ≤ s') (hupper' : b' + d' ≤ t')
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d')
    (hs : s ≤ s') (ht : t ≤ t') (n m k : ℤ) (hnm : n + m = k) :
    (HomologicalComplex.cyclesMap (intervalComplexMap F a b a' b' hab hab' ha hb) n ⊗ₘ
        HomologicalComplex.cyclesMap (intervalComplexMap G c d c' d' hcd hcd' hc hd) m) ≫
      intervalCyclesProduct F G H hMonoH μ hμ a' b' c' d' s' t'
        hab' hcd' hst' hleft' hright' hupper' n m k hnm =
    intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        HomologicalComplex.cyclesMap (intervalComplexMap H s t s' t' hst hst' hs ht) k := by
  apply (cancel_mono ((intervalComplex H s' t' hst').iCycles k)).1
  rw [Category.assoc, intervalCyclesProduct_i]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, HomologicalComplex.cyclesMap_i]
  rw [Category.assoc, HomologicalComplex.cyclesMap_i,
    ← Category.assoc, intervalCyclesProduct_i]
  have h := intervalComponentProduct_naturality F G H hMonoH μ hμ
    a b c d s t a' b' c' d' s' t' hab hcd hst hab' hcd' hst'
      hleft hright hupper hleft' hright' hupper' ha hb hc hd hs ht n m k hnm
  simpa only [← Category.assoc, tensorHom_comp_tensorHom] using
    congrArg
      (fun q : (intervalComplex F a b hab).X n ⊗ (intervalComplex G c d hcd).X m ⟶
          (intervalComplex H s' t' hst').X k =>
        ((intervalComplex F a b hab).iCycles n ⊗ₘ
          (intervalComplex G c d hcd).iCycles m) ≫ q) h

end CategoryTheory.Abelian.SpectralObject
