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

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairing
public import MathlibExt.Algebra.Homology.SpectralSequencePairingAssociativityNaturality
public import MathlibExt.CategoryTheory.Monoidal.PairingDescentCoherence

/-!
# Units of the spectral pairing of a filtered multiplication

A closed degree-zero element of the zero filtration piece gives a canonical class in
every interval `(-ℓ, 0)`, for `ℓ ≥ 1`. If its image in the top complex is a left or right
unit of the actual degreewise multiplication, its interval class is a left or right unit
of the constructed long-interval pairing.

The raw unit equation is restricted through the monomorphic filtration inclusions and
then descended through the interval cokernels, cycles and homology. No unit of an interval
pairing is supplied. The zero-stage coefficient object need not be the monoidal unit: the
input is an actual morphism from that unit. These results use the same tensor coequalizer
hypotheses as the filtered pairing factory, with no flatness or field requirement.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace CategoryTheory.Abelian.SpectralObject

section UnitClass

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

private theorem cochain_next_zero : (ComplexShape.up ℤ).next 0 = 1 :=
  (ComplexShape.up ℤ).next_eq' (by change (0 : ℤ) + 1 = 1; rfl)

private theorem unit_projection_closed (F : EInt ⥤ CochainComplex C ℤ)
    (e : 𝟙_ C ⟶ (F.obj (0 : EInt)).X 0)
    (he : e ≫ (F.obj (0 : EInt)).d 0 1 = 0) (ℓ : ℤ) (hℓ : 1 ≤ ℓ) :
    (e ≫ (intervalComplexπ F (0 - ℓ) 0 (by omega)).f 0) ≫
      (intervalComplex F (0 - ℓ) 0 (by omega)).d 0 1 = 0 := by
  let K := intervalComplex F (0 - ℓ) 0 (by omega)
  let π : F.obj (0 : EInt) ⟶ K := intervalComplexπ F (0 - ℓ) 0 (by omega)
  let f : (F.obj (0 : EInt)).X 0 ⟶ K.X 0 := π.f 0
  let g : K.X 0 ⟶ K.X 1 := K.d 0 1
  let d : (F.obj (0 : EInt)).X 0 ⟶ (F.obj (0 : EInt)).X 1 := (F.obj (0 : EInt)).d 0 1
  have hc : f ≫ g = d ≫ π.f 1 := π.comm 0 1
  change (e ≫ f) ≫ g = 0
  calc
    _ = e ≫ (f ≫ g) := Category.assoc _ _ _
    _ = e ≫ (d ≫ π.f 1) := congrArg (fun v => e ≫ v) hc
    _ = (e ≫ d) ≫ π.f 1 := (Category.assoc _ _ _).symm
    _ = 0 := by rw [he]; exact zero_comp

/-- The interval cohomology class of a closed degree-zero element in the zero filtration
piece. This construction uses the actual quotient projection and its induced cocycle; it
does not assume any multiplication or unit equation. -/
def filteredUnitIntervalClass (F : EInt ⥤ CochainComplex C ℤ)
    (e : 𝟙_ C ⟶ (F.obj (0 : EInt)).X 0)
    (he : e ≫ (F.obj (0 : EInt)).d 0 1 = 0) (ℓ : ℤ) (hℓ : 1 ≤ ℓ) :
    𝟙_ C ⟶ (intervalComplex F (0 - ℓ) 0 (by omega)).homology 0 := by
  let K := intervalComplex F (0 - ℓ) 0 (by omega)
  let π : F.obj (0 : EInt) ⟶ K := intervalComplexπ F (0 - ℓ) 0 (by omega)
  let x : 𝟙_ C ⟶ K.X 0 := e ≫ π.f 0
  have hx : x ≫ K.d 0 1 = 0 := unit_projection_closed F e he ℓ hℓ
  exact K.liftCycles x 1 cochain_next_zero hx ≫ K.homologyπ 0

end UnitClass

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]
  (F : EInt ⥤ CochainComplex C ℤ)
  [HomologicalComplex.HasTensor (F.obj ⊤) (F.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (F.obj (b : EInt))]
  (hMono : ∀ {a b : EInt} (f : a ⟶ b), Mono (F.map f))
  (μ : HomologicalComplex.tensorObj (F.obj ⊤) (F.obj ⊤) ⟶ F.obj ⊤)
  (hμ : MultiplicationPreservesFiltration F F F μ)

private abbrev upperProduct (a b t : ℤ) (hab : a + b ≤ t)
    (n m l : ℤ) (hnm : n + m = l) :
    (F.obj (a : EInt)).X n ⊗ (F.obj (b : EInt)).X m ⟶ (F.obj (t : EInt)).X l :=
  HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (F.obj (b : EInt)) n m l hnm ≫
    (finiteMultiply F F F hMono μ hμ a b ≫
      F.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ (t : EInt)
        by simpa using hab))).f l

private lemma upperProduct_top (a b t : ℤ) (hab : a + b ≤ t)
    (n m l : ℤ) (hnm : n + m = l) :
    upperProduct F hMono μ hμ a b t hab n m l hnm ≫
        (F.map (homOfLE (show (t : EInt) ≤ ⊤ from le_top))).f l =
      ((F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))).f n ⊗ₘ
        (F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))).f m) ≫
        HomologicalComplex.ιTensorObj (F.obj ⊤) (F.obj ⊤) n m l hnm ≫ μ.f l := by
  let u := F.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ (t : EInt)
    by simpa using hab))
  let jt := F.map (homOfLE (show (t : EInt) ≤ ⊤ from le_top))
  have hu : u ≫ jt = F.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)) :=
    (F.map_comp _ _).symm.trans (F.congr_map (Subsingleton.elim _ _))
  have hm : (finiteMultiply F F F hMono μ hμ a b ≫ u) ≫ jt =
      HomologicalComplex.tensorHom
        (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
        (F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) ≫ μ := by
    rw [Category.assoc, hu]
    exact finiteMultiply_comp F F F hMono μ hμ a b
  have h := HomologicalComplex.congr_hom hm l
  simp only [HomologicalComplex.comp_f] at h
  have h' := congrArg
    (fun q : (HomologicalComplex.tensorObj
      (F.obj (a : EInt)) (F.obj (b : EInt))).X l ⟶ (F.obj ⊤).X l =>
        HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (F.obj (b : EInt))
          n m l hnm ≫ q) h
  simpa only [upperProduct, u, jt, Category.assoc, HomologicalComplex.comp_f,
    HomologicalComplex.tensorHom, curriedTensor,
    HomologicalComplex.ιTensorObj, HomologicalComplex.ι_mapBifunctorMap_assoc,
    tensorHom_def] using h'

variable (e : 𝟙_ C ⟶ (F.obj (0 : EInt)).X 0)
  (he : e ≫ (F.obj (0 : EInt)).d 0 1 = 0)
  (ℓ : ℤ) (hℓ : 1 ≤ ℓ)

private abbrev strip (a : ℤ) : CochainComplex C ℤ :=
  intervalComplex F (a - ℓ) a (by omega)

private def unitCycle (e : 𝟙_ C ⟶ (F.obj (0 : EInt)).X 0)
    (he : e ≫ (F.obj (0 : EInt)).d 0 1 = 0) (ℓ : ℤ) (hℓ : 1 ≤ ℓ) :
    𝟙_ C ⟶ (strip F ℓ hℓ 0).cycles 0 := by
  let K := strip F ℓ hℓ 0
  let π : F.obj (0 : EInt) ⟶ K := intervalComplexπ F (0 - ℓ) 0 (by omega)
  let x : 𝟙_ C ⟶ K.X 0 := e ≫ π.f 0
  have hx : x ≫ K.d 0 1 = 0 := unit_projection_closed F e he ℓ hℓ
  exact K.liftCycles x 1 cochain_next_zero hx

private lemma unitCycle_i : unitCycle F e he ℓ hℓ ≫ (strip F ℓ hℓ 0).iCycles 0 =
    e ≫ (intervalComplexπ F (0 - ℓ) 0 (by omega)).f 0 := by
  dsimp only [unitCycle]
  exact (strip F ℓ hℓ 0).liftCycles_i _ _ cochain_next_zero _

private abbrev leftComponent (b n : ℤ) :
    (strip F ℓ hℓ 0).X 0 ⊗ (strip F ℓ hℓ b).X n ⟶ (strip F ℓ hℓ b).X n :=
  intervalComponentProduct F F F hMono μ hμ (0 - ℓ) 0 (b - ℓ) b (b - ℓ) b
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    0 n n (zero_add n)

private abbrev leftCycles (b n : ℤ) :
    (strip F ℓ hℓ 0).cycles 0 ⊗ (strip F ℓ hℓ b).cycles n ⟶
      (strip F ℓ hℓ b).cycles n :=
  intervalCyclesProduct F F F hMono μ hμ (0 - ℓ) 0 (b - ℓ) b (b - ℓ) b
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    0 n n (zero_add n)

private abbrev leftHomology (b n : ℤ) :
    (strip F ℓ hℓ 0).homology 0 ⊗ (strip F ℓ hℓ b).homology n ⟶
      (strip F ℓ hℓ b).homology n :=
  intervalHomologyProduct F F F hMono μ hμ (0 - ℓ) 0 (b - ℓ) b (b - ℓ) b
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    0 n n (zero_add n)

private abbrev rightComponent (b n : ℤ) :
    (strip F ℓ hℓ b).X n ⊗ (strip F ℓ hℓ 0).X 0 ⟶ (strip F ℓ hℓ b).X n :=
  intervalComponentProduct F F F hMono μ hμ (b - ℓ) b (0 - ℓ) 0 (b - ℓ) b
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    n 0 n (add_zero n)

private abbrev rightCycles (b n : ℤ) :
    (strip F ℓ hℓ b).cycles n ⊗ (strip F ℓ hℓ 0).cycles 0 ⟶
      (strip F ℓ hℓ b).cycles n :=
  intervalCyclesProduct F F F hMono μ hμ (b - ℓ) b (0 - ℓ) 0 (b - ℓ) b
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    n 0 n (add_zero n)

private abbrev rightHomology (b n : ℤ) :
    (strip F ℓ hℓ b).homology n ⊗ (strip F ℓ hℓ 0).homology 0 ⟶
      (strip F ℓ hℓ b).homology n :=
  intervalHomologyProduct F F F hMono μ hμ (b - ℓ) b (0 - ℓ) 0 (b - ℓ) b
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    n 0 n (add_zero n)

section LeftUnit

variable (hleft : ∀ n : ℤ,
  ((e ≫ (F.map (homOfLE (show (0 : EInt) ≤ ⊤ from le_top))).f 0) ⊗ₘ
      𝟙 ((F.obj ⊤).X n)) ≫
    HomologicalComplex.ιTensorObj (F.obj ⊤) (F.obj ⊤) 0 n n (zero_add n) ≫ μ.f n =
      (λ_ ((F.obj ⊤).X n)).hom)

include hleft in
private lemma finite_leftUnit (b n : ℤ) :
    (e ⊗ₘ 𝟙 ((F.obj (b : EInt)).X n)) ≫
      upperProduct F hMono μ hμ 0 b b (by omega) 0 n n (zero_add n) =
    (λ_ ((F.obj (b : EInt)).X n)).hom := by
  let j0 := (F.map (homOfLE (show (0 : EInt) ≤ ⊤ from le_top))).f 0
  let jb := (F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))).f n
  let _ : Mono (F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) := hMono _
  let _ : Mono jb := inferInstance
  simpa only [Category.comp_id] using pairing_leftUnit_of_mono
    (a := j0) (b := jb) (d₀ := jb) (e := e) (e' := e ≫ j0)
    (f := upperProduct F hMono μ hμ 0 b b (by omega) 0 n n (zero_add n))
    (f' := HomologicalComplex.ιTensorObj (F.obj ⊤) (F.obj ⊤) 0 n n (zero_add n) ≫ μ.f n)
    (c := 𝟙 _) (c' := 𝟙 _) rfl
    (upperProduct_top F hMono μ hμ 0 b b (by omega) 0 n n (zero_add n))
    (by simp) (by simpa only [Category.comp_id] using hleft n)

include hleft in
private lemma component_leftUnit (b n : ℤ) :
    ((e ≫ (intervalComplexπ F (0 - ℓ) 0 (by omega)).f 0) ⊗ₘ
        𝟙 ((strip F ℓ hℓ b).X n)) ≫ leftComponent F hMono μ hμ ℓ hℓ b n =
      (λ_ ((strip F ℓ hℓ b).X n)).hom := by
  let p0 := (intervalComplexπ F (0 - ℓ) 0 (by omega)).f 0
  let pb := (intervalComplexπ F (b - ℓ) b (by omega)).f n
  let _ : Epi pb := ⟨fun f g h => Cofork.IsColimit.hom_ext
    (intervalComponentIsColimit F (b - ℓ) b (by omega) n) h⟩
  have hp : upperProduct F hMono μ hμ 0 b b (by omega) 0 n n (zero_add n) ≫ pb =
      (p0 ⊗ₘ pb) ≫ leftComponent F hMono μ hμ ℓ hℓ b n := by
    simpa only [leftComponent, upperProduct, rawIntervalComponent, rawIntervalMultiply,
      HomologicalComplex.comp_f, Category.assoc] using
      (intervalComponentProduct_π F F F hMono μ hμ (0 - ℓ) 0 (b - ℓ) b (b - ℓ) b
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        0 n n (zero_add n)).symm
  simpa only [Category.comp_id] using pairing_leftUnit_of_epi
    (a := p0) (b := pb) (d₀ := pb) (e := e) (e' := e ≫ p0)
    (f := upperProduct F hMono μ hμ 0 b b (by omega) 0 n n (zero_add n))
    (f' := leftComponent F hMono μ hμ ℓ hℓ b n) (c := 𝟙 _) (c' := 𝟙 _)
    rfl hp (by simp) (by
      simpa only [Category.comp_id] using
        finite_leftUnit F hMono μ hμ e hleft b n)

include hleft in
private lemma cycles_leftUnit (b n : ℤ) :
    (unitCycle F e he ℓ hℓ ⊗ₘ 𝟙 ((strip F ℓ hℓ b).cycles n)) ≫
      leftCycles F hMono μ hμ ℓ hℓ b n = (λ_ ((strip F ℓ hℓ b).cycles n)).hom := by
  let i0 := (strip F ℓ hℓ 0).iCycles 0
  let ib := (strip F ℓ hℓ b).iCycles n
  simpa only [Category.comp_id] using pairing_leftUnit_of_mono
    (a := i0) (b := ib) (d₀ := ib) (e := unitCycle F e he ℓ hℓ)
    (e' := e ≫ (intervalComplexπ F (0 - ℓ) 0 (by omega)).f 0)
    (f := leftCycles F hMono μ hμ ℓ hℓ b n)
    (f' := leftComponent F hMono μ hμ ℓ hℓ b n) (c := 𝟙 _) (c' := 𝟙 _)
    (unitCycle_i F e he ℓ hℓ)
    (intervalCyclesProduct_i F F F hMono μ hμ (0 - ℓ) 0 (b - ℓ) b (b - ℓ) b
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      0 n n (zero_add n))
    (by simp) (by
      simpa only [Category.comp_id] using
        component_leftUnit F hMono μ hμ e ℓ hℓ hleft b n)

include hleft in
/-- A closed zero-stage element that is a left unit of the raw top multiplication induces
a left unit of every long-interval product. The degreewise raw multiplication equation is
the only unit-law premise; the cohomology unit law is derived. -/
theorem filteredUnitIntervalClass_leftUnit (b n : ℤ) :
    (filteredUnitIntervalClass F e he ℓ hℓ ⊗ₘ
        𝟙 ((ofMonicComplexDiagram F hMono).intervalH n (b - ℓ) b (by omega))) ≫
      (intervalPairingOfFilteredMultiplication F F F hMono hMono hMono μ hμ).longPairTo
        0 n n (zero_add n) 0 b b (zero_add b) ℓ hℓ =
    (λ_ ((ofMonicComplexDiagram F hMono).intervalH n (b - ℓ) b (by omega))).hom := by
  let p0 := (strip F ℓ hℓ 0).homologyπ 0
  let pb := (strip F ℓ hℓ b).homologyπ n
  change ((unitCycle F e he ℓ hℓ ≫ p0) ⊗ₘ
      𝟙 ((strip F ℓ hℓ b).homology n)) ≫ leftHomology F hMono μ hμ ℓ hℓ b n =
    (λ_ ((strip F ℓ hℓ b).homology n)).hom
  simpa only [Category.comp_id] using pairing_leftUnit_of_epi
    (a := p0) (b := pb) (d₀ := pb) (e := unitCycle F e he ℓ hℓ)
    (e' := unitCycle F e he ℓ hℓ ≫ p0)
    (f := leftCycles F hMono μ hμ ℓ hℓ b n)
    (f' := leftHomology F hMono μ hμ ℓ hℓ b n) (c := 𝟙 _) (c' := 𝟙 _)
    rfl
    (intervalHomologyProduct_π F F F hMono μ hμ (0 - ℓ) 0 (b - ℓ) b (b - ℓ) b
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      0 n n (zero_add n)).symm
    (by simp) (by
      simpa only [Category.comp_id] using
        cycles_leftUnit F hMono μ hμ e he ℓ hℓ hleft b n)

end LeftUnit

section RightUnit

variable (hright : ∀ n : ℤ,
  (𝟙 ((F.obj ⊤).X n) ⊗ₘ
      (e ≫ (F.map (homOfLE (show (0 : EInt) ≤ ⊤ from le_top))).f 0)) ≫
    HomologicalComplex.ιTensorObj (F.obj ⊤) (F.obj ⊤) n 0 n (add_zero n) ≫ μ.f n =
      (ρ_ ((F.obj ⊤).X n)).hom)

include hright in
private lemma finite_rightUnit (b n : ℤ) :
    (𝟙 ((F.obj (b : EInt)).X n) ⊗ₘ e) ≫
      upperProduct F hMono μ hμ b 0 b (by omega) n 0 n (add_zero n) =
    (ρ_ ((F.obj (b : EInt)).X n)).hom := by
  let j0 := (F.map (homOfLE (show (0 : EInt) ≤ ⊤ from le_top))).f 0
  let jb := (F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))).f n
  let _ : Mono (F.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) := hMono _
  let _ : Mono jb := inferInstance
  simpa only [Category.comp_id] using pairing_rightUnit_of_mono
    (a := j0) (b := jb) (d₀ := jb) (e := e) (e' := e ≫ j0)
    (f := upperProduct F hMono μ hμ b 0 b (by omega) n 0 n (add_zero n))
    (f' := HomologicalComplex.ιTensorObj (F.obj ⊤) (F.obj ⊤) n 0 n (add_zero n) ≫ μ.f n)
    (c := 𝟙 _) (c' := 𝟙 _) rfl
    (upperProduct_top F hMono μ hμ b 0 b (by omega) n 0 n (add_zero n))
    (by simp) (by simpa only [Category.comp_id] using hright n)

include hright in
private lemma component_rightUnit (b n : ℤ) :
    (𝟙 ((strip F ℓ hℓ b).X n) ⊗ₘ
        (e ≫ (intervalComplexπ F (0 - ℓ) 0 (by omega)).f 0)) ≫
      rightComponent F hMono μ hμ ℓ hℓ b n = (ρ_ ((strip F ℓ hℓ b).X n)).hom := by
  let p0 := (intervalComplexπ F (0 - ℓ) 0 (by omega)).f 0
  let pb := (intervalComplexπ F (b - ℓ) b (by omega)).f n
  let _ : Epi pb := ⟨fun f g h => Cofork.IsColimit.hom_ext
    (intervalComponentIsColimit F (b - ℓ) b (by omega) n) h⟩
  have hp : upperProduct F hMono μ hμ b 0 b (by omega) n 0 n (add_zero n) ≫ pb =
      (pb ⊗ₘ p0) ≫ rightComponent F hMono μ hμ ℓ hℓ b n := by
    simpa only [rightComponent, upperProduct, rawIntervalComponent, rawIntervalMultiply,
      HomologicalComplex.comp_f, Category.assoc] using
      (intervalComponentProduct_π F F F hMono μ hμ (b - ℓ) b (0 - ℓ) 0 (b - ℓ) b
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        n 0 n (add_zero n)).symm
  simpa only [Category.comp_id] using pairing_rightUnit_of_epi
    (a := p0) (b := pb) (d₀ := pb) (e := e) (e' := e ≫ p0)
    (f := upperProduct F hMono μ hμ b 0 b (by omega) n 0 n (add_zero n))
    (f' := rightComponent F hMono μ hμ ℓ hℓ b n) (c := 𝟙 _) (c' := 𝟙 _)
    rfl hp (by simp) (by
      simpa only [Category.comp_id] using
        finite_rightUnit F hMono μ hμ e hright b n)

include hright in
private lemma cycles_rightUnit (b n : ℤ) :
    (𝟙 ((strip F ℓ hℓ b).cycles n) ⊗ₘ unitCycle F e he ℓ hℓ) ≫
      rightCycles F hMono μ hμ ℓ hℓ b n = (ρ_ ((strip F ℓ hℓ b).cycles n)).hom := by
  let i0 := (strip F ℓ hℓ 0).iCycles 0
  let ib := (strip F ℓ hℓ b).iCycles n
  simpa only [Category.comp_id] using pairing_rightUnit_of_mono
    (a := i0) (b := ib) (d₀ := ib) (e := unitCycle F e he ℓ hℓ)
    (e' := e ≫ (intervalComplexπ F (0 - ℓ) 0 (by omega)).f 0)
    (f := rightCycles F hMono μ hμ ℓ hℓ b n)
    (f' := rightComponent F hMono μ hμ ℓ hℓ b n) (c := 𝟙 _) (c' := 𝟙 _)
    (unitCycle_i F e he ℓ hℓ)
    (intervalCyclesProduct_i F F F hMono μ hμ (b - ℓ) b (0 - ℓ) 0 (b - ℓ) b
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      n 0 n (add_zero n))
    (by simp) (by
      simpa only [Category.comp_id] using
        component_rightUnit F hMono μ hμ e ℓ hℓ hright b n)

include hright in
/-- A closed zero-stage element that is a right unit of the raw top multiplication induces
a right unit of every long-interval product. Neither a tensor-unit identification of the
coefficient object nor an interval-product unit is assumed. -/
theorem filteredUnitIntervalClass_rightUnit (b n : ℤ) :
    (𝟙 ((ofMonicComplexDiagram F hMono).intervalH n (b - ℓ) b (by omega)) ⊗ₘ
        filteredUnitIntervalClass F e he ℓ hℓ) ≫
      (intervalPairingOfFilteredMultiplication F F F hMono hMono hMono μ hμ).longPairTo
        n 0 n (add_zero n) b 0 b (add_zero b) ℓ hℓ =
    (ρ_ ((ofMonicComplexDiagram F hMono).intervalH n (b - ℓ) b (by omega))).hom := by
  let p0 := (strip F ℓ hℓ 0).homologyπ 0
  let pb := (strip F ℓ hℓ b).homologyπ n
  change (𝟙 ((strip F ℓ hℓ b).homology n) ⊗ₘ
      (unitCycle F e he ℓ hℓ ≫ p0)) ≫ rightHomology F hMono μ hμ ℓ hℓ b n =
    (ρ_ ((strip F ℓ hℓ b).homology n)).hom
  simpa only [Category.comp_id] using pairing_rightUnit_of_epi
    (a := p0) (b := pb) (d₀ := pb) (e := unitCycle F e he ℓ hℓ)
    (e' := unitCycle F e he ℓ hℓ ≫ p0)
    (f := rightCycles F hMono μ hμ ℓ hℓ b n)
    (f' := rightHomology F hMono μ hμ ℓ hℓ b n) (c := 𝟙 _) (c' := 𝟙 _)
    rfl
    (intervalHomologyProduct_π F F F hMono μ hμ (b - ℓ) b (0 - ℓ) 0 (b - ℓ) b
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      n 0 n (add_zero n)).symm
    (by simp) (by
      simpa only [Category.comp_id] using
        cycles_rightUnit F hMono μ hμ e he ℓ hℓ hright b n)

end RightUnit

end CategoryTheory.Abelian.SpectralObject
