/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairing.Cycles

/-!
# Homology products and their representative computation

The cycle product descends through the two homology cokernels.
Its projection formula, endpoint naturality and representative computation describe
the induced product on interval homology.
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

/-- The interval cohomology product constructed from global filtered chain multiplication.
It is the canonical descent of the cycle product through the two homology cokernels.
The input-denominator and boundary relations have been proved from multiplication. -/
def intervalHomologyProduct
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    (intervalComplex F a b hab).homology n ⊗ (intervalComplex G c d hcd).homology m ⟶
      (intervalComplex H s t hst).homology k :=
  HomologicalComplex.tensorHomologyDesc
    (intervalComplex F a b hab) (n - 1) n (by simp)
    (intervalComplex G c d hcd) (m - 1) m (by simp)
    (intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        (intervalComplex H s t hst).homologyπ k)
    (intervalCyclesProduct_homology_relation F G H hMonoH μ hμ
      a b c d s t hab hcd hst hleft hright hupper n m k hnm)

/-- The product on homology recovers the output homology class of the product of cocycles. -/
@[reassoc]
theorem intervalHomologyProduct_π
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    ((intervalComplex F a b hab).homologyπ n ⊗ₘ
        (intervalComplex G c d hcd).homologyπ m) ≫
      intervalHomologyProduct F G H hMonoH μ hμ a b c d s t
        hab hcd hst hleft hright hupper n m k hnm =
    intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        (intervalComplex H s t hst).homologyπ k :=
  HomologicalComplex.tensor_homologyπ_comp_tensorHomologyDesc
    (intervalComplex F a b hab) (n - 1) n (by simp)
    (intervalComplex G c d hcd) (m - 1) m (by simp) _ _

/-- The constructed interval homology products are natural in all endpoint maps.
The proof descends the already-proved cycle square through the two homology cokernels. -/
theorem intervalHomologyProduct_naturality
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
    (HomologicalComplex.homologyMap (intervalComplexMap F a b a' b' hab hab' ha hb) n ⊗ₘ
        HomologicalComplex.homologyMap (intervalComplexMap G c d c' d' hcd hcd' hc hd) m) ≫
      intervalHomologyProduct F G H hMonoH μ hμ a' b' c' d' s' t'
        hab' hcd' hst' hleft' hright' hupper' n m k hnm =
    intervalHomologyProduct F G H hMonoH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        HomologicalComplex.homologyMap (intervalComplexMap H s t s' t' hst hst' hs ht) k := by
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  let K' := intervalComplex F a' b' hab'
  let L' := intervalComplex G c' d' hcd'
  let M := intervalComplex H s t hst
  let M' := intervalComplex H s' t' hst'
  let f := intervalComplexMap F a b a' b' hab hab' ha hb
  let g := intervalComplexMap G c d c' d' hcd hcd' hc hd
  let h := intervalComplexMap H s t s' t' hst hst' hs ht
  let p := intervalHomologyProduct F G H hMonoH μ hμ a b c d s t
    hab hcd hst hleft hright hupper n m k hnm
  let p' := intervalHomologyProduct F G H hMonoH μ hμ a' b' c' d' s' t'
    hab' hcd' hst' hleft' hright' hupper' n m k hnm
  let q := intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
    hab hcd hst hleft hright hupper n m k hnm
  let q' := intervalCyclesProduct F G H hMonoH μ hμ a' b' c' d' s' t'
    hab' hcd' hst' hleft' hright' hupper' n m k hnm
  have hTensor : (K.homologyπ n ⊗ₘ L.homologyπ m) ≫
      (HomologicalComplex.homologyMap f n ⊗ₘ HomologicalComplex.homologyMap g m) =
    (HomologicalComplex.cyclesMap f n ⊗ₘ HomologicalComplex.cyclesMap g m) ≫
      (K'.homologyπ n ⊗ₘ L'.homologyπ m) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality]
  have hq : (HomologicalComplex.cyclesMap f n ⊗ₘ HomologicalComplex.cyclesMap g m) ≫ q' =
      q ≫ HomologicalComplex.cyclesMap h k :=
    intervalCyclesProduct_naturality F G H hMonoH μ hμ
      a b c d s t a' b' c' d' s' t' hab hcd hst hab' hcd' hst'
      hleft hright hupper hleft' hright' hupper' ha hb hc hd hs ht n m k hnm
  have hp : (K.homologyπ n ⊗ₘ L.homologyπ m) ≫ p = q ≫ M.homologyπ k :=
    intervalHomologyProduct_π F G H hMonoH μ hμ
      a b c d s t hab hcd hst hleft hright hupper n m k hnm
  have hp' : (K'.homologyπ n ⊗ₘ L'.homologyπ m) ≫ p' = q' ≫ M'.homologyπ k :=
    intervalHomologyProduct_π F G H hMonoH μ hμ
      a' b' c' d' s' t' hab' hcd' hst' hleft' hright' hupper' n m k hnm
  apply HomologicalComplex.tensor_homologyπ_hom_ext
    K (n - 1) n (by simp) L (m - 1) m (by simp)
  calc
    _ = ((K.homologyπ n ⊗ₘ L.homologyπ m) ≫
        (HomologicalComplex.homologyMap f n ⊗ₘ HomologicalComplex.homologyMap g m)) ≫ p' :=
      (Category.assoc _ _ _).symm
    _ = ((HomologicalComplex.cyclesMap f n ⊗ₘ HomologicalComplex.cyclesMap g m) ≫
        (K'.homologyπ n ⊗ₘ L'.homologyπ m)) ≫ p' := congrArg (fun z => z ≫ p') hTensor
    _ = (HomologicalComplex.cyclesMap f n ⊗ₘ HomologicalComplex.cyclesMap g m) ≫
        (q' ≫ M'.homologyπ k) := by rw [Category.assoc, hp']
    _ = (q ≫ HomologicalComplex.cyclesMap h k) ≫ M'.homologyπ k := by
      rw [← Category.assoc, hq]
    _ = q ≫ (M.homologyπ k ≫ HomologicalComplex.homologyMap h k) := by
      rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality]
    _ = ((K.homologyπ n ⊗ₘ L.homologyπ m) ≫ p) ≫ HomologicalComplex.homologyMap h k := by
      rw [← Category.assoc, ← hp]
    _ = _ := Category.assoc _ _ _

/-- In a monoidal abelian category where tensoring preserves coequalizers, relative cocycle
representatives `x : U → F_b^n` and `y : V → G_d^m` multiply to the class of their actual
chain-level product in `H_t/H_s`, for `n+m=k`, `a+d≤s`, `b+c≤s` and `b+d≤t`.
The output cocycle equation and this class formula follow from the constructed quotient and
homology products; they are conclusions rather than additional inputs. -/
theorem intervalHomologyProduct_representative
    (hMonoH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ)
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) {U V : C}
    (x : U ⟶ (F.obj (b : EInt)).X n) (y : V ⟶ (G.obj (d : EInt)).X m)
    (hx : (x ≫ (intervalComplexπ F a b hab).f n) ≫
      (intervalComplex F a b hab).d n (n + 1) = 0)
    (hy : (y ≫ (intervalComplexπ G c d hcd).f m) ≫
      (intervalComplex G c d hcd).d m (m + 1) = 0) :
    let K := intervalComplex F a b hab
    let L := intervalComplex G c d hcd
    let M := intervalComplex H s t hst
    let lx := K.liftCycles (x ≫ (intervalComplexπ F a b hab).f n) (n + 1) (by simp) hx
    let ly := L.liftCycles (y ≫ (intervalComplexπ G c d hcd).f m) (m + 1) (by simp) hy
    let z := (x ⊗ₘ y) ≫ rawIntervalComponent F G H hMonoH μ hμ b d s t
      hst hupper n m k hnm
    ∃ hz : z ≫ M.d k (k + 1) = 0,
      ((lx ≫ K.homologyπ n) ⊗ₘ (ly ≫ L.homologyπ m)) ≫
          intervalHomologyProduct F G H hMonoH μ hμ a b c d s t
            hab hcd hst hleft hright hupper n m k hnm =
        M.liftCycles z (k + 1) (by simp) hz ≫ M.homologyπ k := by
  dsimp only
  let K := intervalComplex F a b hab
  let L := intervalComplex G c d hcd
  let M := intervalComplex H s t hst
  let lx := K.liftCycles (x ≫ (intervalComplexπ F a b hab).f n) (n + 1) (by simp) hx
  let ly := L.liftCycles (y ≫ (intervalComplexπ G c d hcd).f m) (m + 1) (by simp) hy
  let q := intervalCyclesProduct F G H hMonoH μ hμ a b c d s t
    hab hcd hst hleft hright hupper n m k hnm
  let z := (x ⊗ₘ y) ≫ rawIntervalComponent F G H hMonoH μ hμ b d s t
    hst hupper n m k hnm
  have hzq : ((lx ⊗ₘ ly) ≫ q) ≫ M.iCycles k = z := by
    rw [Category.assoc, intervalCyclesProduct_i, ← Category.assoc,
      tensorHom_comp_tensorHom, K.liftCycles_i, L.liftCycles_i,
      ← tensorHom_comp_tensorHom, Category.assoc, intervalComponentProduct_π]
  have hz : z ≫ M.d k (k + 1) = 0 := by
    rw [← hzq, Category.assoc, M.iCycles_d k (k + 1), comp_zero]
  refine ⟨hz, ?_⟩
  have hlift : (lx ⊗ₘ ly) ≫ q = M.liftCycles z (k + 1) (by simp) hz := by
    apply (cancel_mono (M.iCycles k)).1
    rw [hzq, M.liftCycles_i]
  rw [← tensorHom_comp_tensorHom, Category.assoc, intervalHomologyProduct_π,
    ← Category.assoc, hlift]

end CategoryTheory.Abelian.SpectralObject
