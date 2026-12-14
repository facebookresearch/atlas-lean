/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.StarSilverDollar
import MathlibExt.GameTheory.SpragueGrundyZero
import Mathlib.Tactic

open MathlibExt.GameTheory.StarSilverDollar MetaMathlibExt MetaMathlibExt.SpragueGrundy

namespace MathlibExtTest.GameTheory.StarSilverDollar

private def mixedHead : Position 2 := .head (fun i => if i = 0 then 0 else 1)
  (fun i => if i = 0 then none else some 2)
private def mixed : Position 2 := ((mixedHead.pair 0 3 8).pair 1 4 8).pair 0 10 14

-- Left and right endpoints of an outer pair have different barriers. The inner endpoint
-- cannot enter the preceding pair; the outer endpoint cannot pass the inner one.
example : ((mixedHead.pair 0 3 8).pair 1 4 8).pair 0 9 14 ∈ mixed.slides ∧
    ((mixedHead.pair 0 3 8).pair 1 4 8).pair 0 8 14 ∉ mixed.slides ∧
    ((mixedHead.pair 0 3 8).pair 1 4 8).pair 0 10 9 ∉ mixed.slides := by decide

-- With odd/even arm sizes five and four, the head is locked and the three gaps give value four.
example : SpragueGrundy.Equiv mixed.game (nimHeap 4) := by
  have hv : mixed.Valid := by
    norm_num [mixed, mixedHead, Position.Valid, Position.rim, Fin.forall_fin_two]
  obtain ⟨h, ⟨hh, hfull⟩, -⟩ := Position.equiv_nimHeap_head_xor_tail mixed hv
  have hp : IsP mixedHead.game mixedHead := by
    apply (isP_iff _ _).2
    intro q hq
    change q ∈ mixedHead.slides at hq
    rw [show mixedHead.slides = ∅ by decide] at hq
    exact (Finset.notMem_empty _ hq).elim
  have he := (isP_start_iff_of_equiv_nimHeap mixedHead.game h hh).1 hp
  subst h
  exact hfull

private def free : Position 2 := .head (fun _ => 1) (fun _ => none)
private def entered (i : Fin 2) : Position 2 :=
  .head (Function.update (fun _ => 1) i 0) (fun _ => none)

private theorem enter_mem (i : Fin 2) : entered i ∈ free.slides := by
  unfold free Position.slides
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
  exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩

-- Either arm may enter a free origin; once occupied it blocks the other arm.
example : entered 0 ∈ free.slides ∧ entered 1 ∈ free.slides ∧ (entered 0).slides = ∅ :=
  ⟨enter_mem 0, enter_mem 1, by decide⟩

-- Moving a head coin leaves the two outer cells in place.
example : (entered 0).pair 1 5 9 ∈ (free.pair 1 5 9).slides :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (enter_mem 0)))

#print axioms Position.equiv_nimHeap_head_xor_tail

end MathlibExtTest.GameTheory.StarSilverDollar
