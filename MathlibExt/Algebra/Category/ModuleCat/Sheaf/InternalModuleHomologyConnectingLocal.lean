/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyLocal
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Local witnesses for the connecting morphism of sheaf-module homology

A lift of a represented cycle along the degreewise quotient gives a left-hand cycle
by applying the middle differential and factoring through the left inclusion. The
class of that cycle is the value of the native connecting morphism. The construction
applies to local section lifts and does not require epimorphisms on sections.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] CommRingObj.ofSheaf

local notation "E" => moduleSheafEquivalence
local notation "A" => underlyingRingSheaf

variable {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex (SheafOfModules.{w} (A J R)) c)}
  (hS : S.ShortExact) {i j : ι} (hij : c.Rel i j)

/-- For a cycle section and an actual lift of its underlying section, the left cycle obtained
from the middle differential represents the native connecting image. The factorization uses
`d i j`, not its negative. -/
theorem internalHomology_connecting_of_section_lift (V : C)
    (z : (S.X₃.cycles i).val.obj (op V)) (b : (S.X₂.X i).val.obj (op V))
    (hb : (S.g.f i).val.app (op V) b = (S.X₃.iCycles i).val.app (op V) z) :
    ∃ t : (S.X₁.cycles j).val.obj (op V),
      (S.f.f j).val.app (op V) ((S.X₁.iCycles j).val.app (op V) t) =
        (S.X₂.d i j).val.app (op V) b ∧
      ((E J R).inverse.map (hS.δ i j hij)).hom.hom.app (op V)
        (((E J R).inverse.map (S.X₃.homologyπ i)).hom.hom.app (op V) z) =
        ((E J R).inverse.map (S.X₁.homologyπ j)).hom.hom.app (op V) t := by
  let P := pullback (S.g.f i) (S.X₃.iCycles i)
  let p : P ⟶ S.X₂.X i := pullback.fst _ _
  let q : P ⟶ S.X₃.cycles i := pullback.snd _ _
  have hpq : p ≫ S.g.f i = q ≫ S.X₃.iCycles i := pullback.condition
  let T := S.map (HomologicalComplex.eval (SheafOfModules (A J R)) c j)
  have hj : T.ShortExact := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS j
  let : Mono T.f := hj.mono_f
  have hd : (p ≫ S.X₂.d i j) ≫ T.g = 0 := by
    change (p ≫ S.X₂.d i j) ≫ S.g.f j = 0
    rw [Category.assoc, ← S.g.comm, ← Category.assoc, hpq, Category.assoc,
      HomologicalComplex.iCycles_d, comp_zero]
  let a : P ⟶ S.X₁.X j := hj.exact.lift (p ≫ S.X₂.d i j) hd
  have ha : a ≫ S.f.f j = p ≫ S.X₂.d i j := hj.exact.lift_f _ _
  have hk (k : ι) : a ≫ S.X₁.d j k = 0 := by
    have := hS.mono_f
    rw [← cancel_mono (S.f.f k), Category.assoc, ← S.f.comm, ← Category.assoc, ha,
      Category.assoc, HomologicalComplex.d_comp_d, comp_zero, zero_comp]
  let l := S.X₁.liftCycles a (c.next j) rfl (hk (c.next j))
  have hl : l ≫ S.X₁.iCycles j = a := HomologicalComplex.liftCycles_i _ _ _ _ _
  have hq : S.X₃.liftCycles' (q ≫ S.X₃.iCycles i) j hij
      (by rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]) = q := by
    apply (cancel_mono (S.X₃.iCycles i)).mp
    exact HomologicalComplex.liftCycles_i _ _ _ _ _
  have hδ : q ≫ S.X₃.homologyπ i ≫ hS.δ i j hij = l ≫ S.X₁.homologyπ j := by
    have he := hS.δ_eq i j hij (q ≫ S.X₃.iCycles i)
      (by rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]) p hpq a ha (c.next j) rfl
    exact hq ▸ he
  let G := SheafOfModules.evaluation (underlyingRingSheaf J R) (op V) ⋙ forget _
  have hpb := G.map_isPullback (IsPullback.of_hasPullback (S.g.f i) (S.X₃.iCycles i))
  obtain ⟨r, hrp, hrq⟩ := Types.exists_of_isPullback hpb b z hb
  change p.val.app (op V) r = b at hrp
  change q.val.app (op V) r = z at hrq
  refine ⟨l.val.app (op V) r, ?_, ?_⟩
  · have he := congrArg (fun f : P ⟶ S.X₂.X j ↦ f.val.app (op V) r)
      (show (l ≫ S.X₁.iCycles j) ≫ S.f.f j = p ≫ S.X₂.d i j by rw [hl, ha])
    change (S.f.f j).val.app (op V) ((S.X₁.iCycles j).val.app (op V) (l.val.app (op V) r)) =
      (S.X₂.d i j).val.app (op V) (p.val.app (op V) r) at he
    rw [hrp] at he
    exact he
  · have he := congrArg (fun f : P ⟶ S.X₁.homology j ↦ f.val.app (op V) r) hδ
    change (hS.δ i j hij).val.app (op V)
      ((S.X₃.homologyπ i).val.app (op V) (q.val.app (op V) r)) = _ at he
    rw [hrq] at he
    exact he

/-- A covering sieve of actual lifts of a cycle section gives, on that same sieve, left cycles
representing the restriction of the connecting image. The witnesses in the middle complex
are the supplied lifts, not lifts of the homology class in a presheaf of homology groups. -/
theorem internalHomology_connecting_on_cover {U : C}
    (z : (S.X₃.cycles i).val.obj (op U)) (T : Sieve U) (hT : T ∈ J U)
    (hb : ∀ ⦃V : C⦄ (k : V ⟶ U), T k → ∃ b : (S.X₂.X i).val.obj (op V),
      (S.g.f i).val.app (op V) b =
        (S.X₃.iCycles i).val.app (op V) ((S.X₃.cycles i).val.map k.op z)) :
    T ∈ J U ∧ ∀ ⦃V : C⦄ (k : V ⟶ U), T k →
      ∃ (b : (S.X₂.X i).val.obj (op V)) (t : (S.X₁.cycles j).val.obj (op V)),
        (S.g.f i).val.app (op V) b =
          (S.X₃.iCycles i).val.app (op V) ((S.X₃.cycles i).val.map k.op z) ∧
        (S.f.f j).val.app (op V) ((S.X₁.iCycles j).val.app (op V) t) =
          (S.X₂.d i j).val.app (op V) b ∧
        ((E J R).inverse.map (S.X₁.homologyπ j)).hom.hom.app (op V) t =
          (S.X₁.homology j).val.map k.op
            (((E J R).inverse.map (hS.δ i j hij)).hom.hom.app (op U)
              (((E J R).inverse.map (S.X₃.homologyπ i)).hom.hom.app (op U) z)) := by
  refine ⟨hT, ?_⟩
  intro V k hk
  obtain ⟨b, hb⟩ := hb k hk
  obtain ⟨t, ht, hc⟩ := internalHomology_connecting_of_section_lift J R hS hij V _ b hb
  refine ⟨b, t, hb, ht, hc.symm.trans ?_⟩
  change (hS.δ i j hij).val.app (op V)
      ((S.X₃.homologyπ i).val.app (op V) ((S.X₃.cycles i).val.map k.op z)) =
    (S.X₁.homology j).val.map k.op
      ((hS.δ i j hij).val.app (op U) ((S.X₃.homologyπ i).val.app (op U) z))
  rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]

/-- Every represented cycle has a covering sieve on which it has middle-complex lifts.
On that sieve their differentials give representatives of the native connecting image. -/
theorem internalHomology_connecting_exists_local_witness {U : C}
    (z : (S.X₃.cycles i).val.obj (op U)) :
    ∃ T : Sieve U, T ∈ J U ∧ ∀ ⦃V : C⦄ (k : V ⟶ U), T k →
      ∃ (b : (S.X₂.X i).val.obj (op V)) (t : (S.X₁.cycles j).val.obj (op V)),
        (S.g.f i).val.app (op V) b =
          (S.X₃.iCycles i).val.app (op V) ((S.X₃.cycles i).val.map k.op z) ∧
        (S.f.f j).val.app (op V) ((S.X₁.iCycles j).val.app (op V) t) =
          (S.X₂.d i j).val.app (op V) b ∧
        ((E J R).inverse.map (S.X₁.homologyπ j)).hom.hom.app (op V) t =
          (S.X₁.homology j).val.map k.op
            (((E J R).inverse.map (hS.δ i j hij)).hom.hom.app (op U)
              (((E J R).inverse.map (S.X₃.homologyπ i)).hom.hom.app (op U) z)) := by
  let K := ShortComplex.mk (S.g.f i) (0 : S.X₃.X i ⟶ S.X₃.X i) (by simp)
  have := hS.epi_g
  have hExact : K.Exact := (K.exact_iff_epi rfl).2 (show Epi (S.g.f i) by infer_instance)
  have hZero : IsZero K.homology := K.exact_iff_isZero_homology.mp hExact
  let : IsIso K.iCycles := K.isIso_iCycles rfl
  let s := (S.X₃.iCycles i).val.app (op U) z
  let x := (inv K.iCycles).val.app (op U) s
  have hx : K.iCycles.val.app (op U) x = s :=
    congrArg (fun f : S.X₃.X i ⟶ S.X₃.X i ↦ f.val.app (op U) s) (IsIso.inv_hom_id K.iCycles)
  have hπ : K.homologyπ = 0 := hZero.eq_of_tgt _ _
  have hxπ : ((E J R).inverse.map K.homologyπ).hom.hom.app (op U) x =
      (0 : K.homology.val.obj (op U)) := by
    change K.homologyπ.val.app (op U) x = _
    have hπ' := congrArg (fun f : K.cycles ⟶ K.homology ↦ f.val.app (op U) x) hπ
    exact hπ'.trans (LinearMap.zero_apply (M := K.cycles.val.obj (op U))
      (M₂ := K.homology.val.obj (op U)) x)
  obtain ⟨T, hT, hLift⟩ := (internalHomologyπ_eq_zero_iff_local_boundaries J R K U x).mp hxπ
  refine ⟨T, internalHomology_connecting_on_cover J R hS hij z T hT ?_⟩
  intro V k hk
  obtain ⟨b, hb⟩ := hLift k hk
  refine ⟨b, ?_⟩
  have he := congrArg (fun f : S.X₂.X i ⟶ S.X₃.X i ↦ f.val.app (op V) b) K.toCycles_i
  change K.iCycles.val.app (op V) (K.toCycles.val.app (op V) b) =
    (S.g.f i).val.app (op V) b at he
  rw [← he, hb, PresheafOfModules.naturality_apply, hx, PresheafOfModules.naturality_apply]

end CategoryTheory.ModuleObj
