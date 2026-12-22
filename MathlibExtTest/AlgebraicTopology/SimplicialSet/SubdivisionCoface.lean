/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.Data.Fin.VecNotation

/-! # Original coface inclusions and fine flag deletions in standard subdivision -/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Opposite Simplicial

namespace MathlibExtTest.SubdivisionCoface

noncomputable abbrev Sd (n : ℕ) := SSet.sd.obj (Δ[n] : SSet.{0})
abbrev Cell (n k : ℕ) := (Sd n).obj (op ⦋k⦌)
abbrev Vertex (n : ℕ) := ULift.{0} (Fin (n + 1))
abbrev Face (n : ℕ) := PartialOrder.NonemptyFiniteChains (Vertex n)
abbrev Representation (n k : ℕ) := (SimplexCategory.sd.{0}.obj ⦋n⦌).obj (op ⦋k⦌)

private noncomputable def represent {n k : ℕ} (x : Cell n k) : Representation n k :=
  (SSet.stdSimplex.sdIso.app ⦋n⦌).hom.app _ x

/-- Read the vertex support from the genuine representable subdivision isomorphism. -/
@[no_expose] noncomputable def support {n k : ℕ} (x : Cell n k) (j : Fin (k + 1)) :
    Finset (Vertex n) := ((represent x).obj j : Face n).finset

/-- The original coface includes vertices of each support; it does not delete a flag entry. -/
theorem old_image {n k : ℕ} (i : Fin (n + 2)) (x : Cell n k) (j : Fin (k + 1)) :
    support ((SSet.sd.map (SSet.stdSimplex.δ i)).app (op ⦋k⦌) x) j =
      (support x j).image (fun a => ULift.up (i.succAbove a.down)) := by
  have h := SSet.stdSimplex.sdIso.hom.naturality (SimplexCategory.δ i)
  have he := congrArg (fun f => f.app (op ⦋k⦌) x) h
  change represent ((SSet.sd.map (SSet.stdSimplex.δ i)).app (op ⦋k⦌) x) =
    (SimplexCategory.sd.{0}.map (SimplexCategory.δ i)).app (op ⦋k⦌) (represent x) at he
  unfold support
  rw [he]
  let inclusion : Vertex n →o Vertex (n + 1) :=
    (SimplexCategory.toPartOrd.{0}.map (SimplexCategory.δ i)).hom
  let face : Face n := (represent x).obj j
  change (face.map inclusion).finset = face.finset.image _
  have happ (a : Vertex n) : inclusion a = ULift.up (i.succAbove a.down) := by
    cases a
    rfl
  ext a
  simp only [PartialOrder.NonemptyFiniteChains.mem_map_iff, Finset.mem_image, happ]

/-- A fine coface removes one flag position without applying any map to the supports. -/
theorem fine_position {n k : ℕ} (x : Cell n (k + 1)) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    support ((Sd n).δ i x) j = support x (i.succAbove j) := by
  have he : represent ((Sd n).δ i x) = (SimplexCategory.sd.{0}.obj ⦋n⦌).δ i (represent x) :=
    (SSet.stdSimplex.sdIso.app ⦋n⦌).hom.naturality_apply (SimplexCategory.δ i).op x
  unfold support
  rw [he]
  exact congrArg (fun face : Face n => face.finset) (nerve.δ_obj i (represent x) j)

private noncomputable def flagCell {n k : ℕ} (F : Fin (k + 1) → Finset (Vertex n))
    (nonempty : ∀ j, (F j).Nonempty) (strict : StrictMono F) : (Sd n).nonDegenerate k := by
  let chain : Fin (k + 1) →o Face n :=
    ⟨fun j => ⟨F j, nonempty j, fun a b => le_total a.val b.val⟩, strict.monotone⟩
  let nerveFlag : Representation n k := chain.monotone.functor
  refine ⟨(SSet.stdSimplex.sdIso.app ⦋n⦌).inv.app _ nerveFlag, ?_⟩
  apply (SSet.nonDegenerate_iff_of_isIso (SSet.stdSimplex.sdIso.app ⦋n⦌).inv nerveFlag).mpr
  exact (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono nerveFlag).mpr strict

private theorem support_flagCell {n k : ℕ} (F : Fin (k + 1) → Finset (Vertex n))
    (nonempty : ∀ j, (F j).Nonempty) (strict : StrictMono F) :
    support (flagCell F nonempty strict).val = F := by
  funext j
  have h : represent (flagCell F nonempty strict).val =
      (show Fin (k + 1) →o Face n from
        ⟨fun i => ⟨F i, nonempty i, fun a b => le_total a.val b.val⟩,
          strict.monotone⟩).monotone.functor :=
    ((SSet.stdSimplex.sdIso.app ⦋n⦌).app (op ⦋k⦌)).toEquiv.apply_symm_apply _
  exact congrArg (fun r : Representation n k => (r.obj j : Face n).finset) h

private def lower : Fin 4 → Finset (Vertex 3) :=
  ![{⟨1⟩}, {⟨1⟩, ⟨3⟩}, {⟨0⟩, ⟨1⟩, ⟨3⟩}, Finset.univ]

private def full : Fin 5 → Finset (Vertex 4) :=
  ![{⟨1⟩}, {⟨1⟩, ⟨4⟩}, {⟨0⟩, ⟨1⟩, ⟨4⟩}, {⟨0⟩, ⟨1⟩, ⟨3⟩, ⟨4⟩}, Finset.univ]

private theorem lower_strict : StrictMono lower := by
  change ∀ i j : Fin 4, i < j → lower i < lower j
  decide

private theorem full_strict : StrictMono full := by
  change ∀ i j : Fin 5, i < j → full i < full j
  decide

private noncomputable def lowerCell : (Sd 3).nonDegenerate 3 :=
  flagCell lower (by decide) lower_strict

private noncomputable def fullCell : (Sd 4).nonDegenerate 4 :=
  flagCell full (by decide) full_strict

private theorem support_lower : support lowerCell.val = lower := support_flagCell ..
private theorem support_full : support fullCell.val = full := support_flagCell ..

private theorem support_injective (n k : ℕ) : Function.Injective (support (n := n) (k := k)) := by
  intro x y he
  apply ((SSet.stdSimplex.sdIso.app ⦋n⦌).app (op ⦋k⦌)).toEquiv.injective
  change represent x = represent y
  apply nerve.ext_of_isThin
  funext j
  exact PartialOrder.NonemptyFiniteChains.ext (congrFun he j)

/-- Old `δ 2` equals fine `δ 4` on the chosen extension; fine `δ 1` instead retains `univ`. -/
theorem literal_cofaces : ∃ (w : (Sd 3).nonDegenerate 3) (t : (Sd 4).nonDegenerate 4),
    (SSet.sd.map (SSet.stdSimplex.δ (2 : Fin 5))).app (op ⦋3⦌) w.val = (Sd 4).δ 4 t.val ∧
    support ((Sd 4).δ 4 t.val) =
      ![{⟨1⟩}, {⟨1⟩, ⟨4⟩}, {⟨0⟩, ⟨1⟩, ⟨4⟩}, {⟨0⟩, ⟨1⟩, ⟨3⟩, ⟨4⟩}] ∧
    support ((Sd 4).δ 1 t.val) =
      ![{⟨1⟩}, {⟨0⟩, ⟨1⟩, ⟨4⟩}, {⟨0⟩, ⟨1⟩, ⟨3⟩, ⟨4⟩}, Finset.univ] ∧
    (Sd 4).δ 1 t.val ≠ (Sd 4).δ 4 t.val := by
  refine ⟨lowerCell, fullCell, ?_, ?_, ?_, ?_⟩
  · apply support_injective 4 3
    funext j
    rw [old_image, fine_position, support_lower, support_full]
    exact (by decide : ∀ j : Fin 4,
      (lower j).image (fun a => ULift.up ((2 : Fin 5).succAbove a.down)) =
        full ((4 : Fin 5).succAbove j)) j
  · funext j
    rw [fine_position, support_full]
    exact (by decide : ∀ j : Fin 4, full ((4 : Fin 5).succAbove j) =
      (![ {⟨1⟩}, {⟨1⟩, ⟨4⟩}, {⟨0⟩, ⟨1⟩, ⟨4⟩}, {⟨0⟩, ⟨1⟩, ⟨3⟩, ⟨4⟩}] :
        Fin 4 → Finset (Vertex 4)) j) j
  · funext j
    rw [fine_position, support_full]
    exact (by decide : ∀ j : Fin 4, full ((1 : Fin 5).succAbove j) =
      (![ {⟨1⟩}, {⟨0⟩, ⟨1⟩, ⟨4⟩}, {⟨0⟩, ⟨1⟩, ⟨3⟩, ⟨4⟩}, Finset.univ] :
        Fin 4 → Finset (Vertex 4)) j) j
  · intro he
    have h := congrArg (fun z : Cell 4 3 => support z 3) he
    rw [fine_position, fine_position, support_full] at h
    exact (by decide : full ((1 : Fin 5).succAbove 3) ≠ full ((4 : Fin 5).succAbove 3)) h

end MathlibExtTest.SubdivisionCoface
