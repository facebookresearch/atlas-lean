/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.PosetJumps.Layers
import Mathlib.Data.List.MinMax

/-!
# The jump number of a finite poset

Minimize the number of consecutive incomparable pairs, not the number of incomparable
pairs in the poset. The solver works on the induced order on the supplied elements and
returns an optimal linear extension. A covering input gives the jump number for the
original ambient poset and a decomposition of its extension into increasing chain runs.
-/

public section

namespace Cslib.Algorithms.Lean.PosetJumps

open Finset FinPoset FinPoset.JumpNumber

variable {P : Type*} [PartialOrder P] [DecidableEq P] [DecidableLE P] [DecidableLT P]

/-- **Linear extension on the supplied carrier.** The order lists exactly the distinct
input elements once and reverses no strict comparison. The input enumeration itself need
not be sorted and may contain repeated elements.

Source: Cavalcante et al., [§1, p. 3](https://arxiv.org/pdf/2209.01270v1#page=3), for linear
extensions; the explicit carrier makes the finite algorithm executable on an ambient poset. -/
@[expose] def Extends (xs l : List P) := l.Nodup ∧ l.toFinset = xs.toFinset ∧
  l.Pairwise (fun a b => ¬ b < a)

omit [DecidableLE P] [DecidableLT P] in
private lemma exists_order (xs : List P) : ∃ l, Extends xs l := by
  classical
  let Q := ↥xs.toFinset
  obtain ⟨f,hf⟩ := FinPoset.nonempty_linearExtensions Q
  let v := (linearExtensionListsEquivLinearExtensions (P := Q)).symm ⟨f,hf⟩
  obtain ⟨nd,all,pw⟩ := mem_linearExtensionLists.mp v.property
  refine ⟨v.val.map Subtype.val,nd.map Subtype.val_injective,?_,?_⟩
  · ext x; simp only [List.mem_toFinset,List.mem_map]; constructor
    · rintro ⟨z,_,rfl⟩; exact List.mem_toFinset.mp z.property
    · intro m; let z : Q := ⟨x,List.mem_toFinset.mpr m⟩; exact ⟨z,all z,rfl⟩
  · exact List.pairwise_map.mpr pw

omit [DecidableLE P] [DecidableLT P] in
private theorem whole {xs l : List P} :
    Extends xs l ↔ Prefix xs l ∧ l.length = xs.toFinset.card := by
  constructor
  · rintro ⟨nd,eq,pw⟩; have same (x : P) : x ∈ l ↔ x ∈ xs := by simpa using (Finset.ext_iff.mp eq x)
    exact ⟨⟨nd,fun _ m => (same _).mp m,pw,fun _ _ x mx _ => (same x).mpr mx⟩,
      by rw [← List.toFinset_card_of_nodup nd,eq]⟩
  · rintro ⟨⟨nd,sub,pw,_⟩,len⟩; refine ⟨nd,eq_of_subset_of_card_le ?_ ?_,pw⟩
    · exact fun _ m => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp m))
    · rw [List.toFinset_card_of_nodup nd,len]

/-- **Minimum-jump list and its cost.** For the induced order on the original elements,
select a minimum-cost terminal row among all last elements. The empty carrier has an
empty optimal extension and zero jumps.

Source: the classical objective in Cavalcante et al., [§1](https://arxiv.org/pdf/2209.01270v1#page=3).
The endpoint-indexed dynamic program and reconstruction are given here. -/
def solve (xs : List P) : ℕ × List P :=
  (((layer xs xs.toFinset.card).minOn? fun r => r.2.1).map Prod.snd).getD (0,[])

/-- **Attainment and global optimality on the given elements.** The returned list is a
linear extension, its jump count is the reported value, and no other linear extension of
these elements has fewer jumps. This holds even if the input is only a subset of an
ambient poset or its enumeration repeats an element.

Source: Cavalcante et al., [§1, p. 3](https://arxiv.org/pdf/2209.01270v1#page=3), define the
minimum over linear extensions. The computation and all-orders comparison are proved here. -/
theorem solve_spec (xs : List P) : Extends xs (solve xs).2 ∧ jumps (solve xs).2 = (solve xs).1 ∧
    IsLeast {t | ∃ l, Extends xs l ∧ jumps l = t} (solve xs).1 := by
  let rs := layer xs xs.toFinset.card
  obtain ⟨_,sound,covers⟩ := layer_spec xs xs.toFinset.card
  obtain ⟨l,legal⟩ := exists_order xs; obtain ⟨pre,len⟩ := whole.mp legal
  obtain ⟨_,m,_⟩ := covers l pre len; have ne : rs ≠ [] := List.ne_nil_of_mem m
  let r := rs.minOn (fun z => z.2.1) ne
  have mem : r ∈ rs := List.minOn_mem
  have eq : solve xs = r.2 := by unfold solve; rw [List.minOn?_eq_some_minOn ne]; rfl
  rw [eq]; obtain ⟨ok,count,_,cost⟩ := sound _ mem; have extn := whole.mpr ⟨ok,count⟩
  refine ⟨extn,cost.symm,⟨_,extn,cost.symm⟩,?_⟩; rintro _ ⟨q,full,rfl⟩
  obtain ⟨admiss,size⟩ := whole.mp full; obtain ⟨z,zmem,_,le⟩ := covers q admiss size
  exact (List.apply_minOn_le_of_mem (f := fun z => z.2.1) zmem).trans le

omit [DecidableLE P] [DecidableLT P] in
private theorem ext_iff {xs : List P} (all : ∀ x, x ∈ xs) (l : List P) :
    Extends xs l ↔ l ∈ linearExtensionLists P := by
  constructor
  · rintro ⟨nd,eq,pw⟩; refine ⟨nd,?_,pw⟩; intro x
    apply List.mem_toFinset.mp; rw [eq]; exact List.mem_toFinset.mpr (all x)
  · rintro ⟨nd,mem,pw⟩; exact ⟨nd,by ext x; simp [all x,mem x],pw⟩

/-- **Exact classical jump number.** For an enumeration covering the finite poset,
the optimizer returns a member of the existing `linearExtensionLists` and its cost is the
least number of jumps over that entire set, not just over greedy extensions.

Source: Cavalcante et al., [§1](https://arxiv.org/pdf/2209.01270v1#page=3), for the linear
jump objective. The correspondence with the existing extension API is proved here. -/
theorem jump_number (xs : List P) (all : ∀ x, x ∈ xs) :
    (solve xs).2 ∈ linearExtensionLists P ∧ jumps (solve xs).2 = (solve xs).1 ∧
      IsLeast {t | ∃ l ∈ linearExtensionLists P, jumps l = t} (solve xs).1 := by
  obtain ⟨valid,cost,best⟩ := solve_spec xs
  have extn := (ext_iff all _).mp valid
  exact ⟨extn,cost,⟨_,extn,cost⟩,fun _ ⟨q,h,e⟩ => best.2 ⟨q,(ext_iff all _).mpr h,e⟩⟩

/-- **Return the minimum, its attaining order and its chain runs.** Split the winning
order after optimization. Empty input yields zero jumps, no elements and no runs.

Source: computed here for the ordinary jump problem in Cavalcante et al.,
[§1](https://arxiv.org/pdf/2209.01270v1#page=3). -/
@[expose] def certificate (xs : List P) : ℕ × List P × List (List P) :=
  let (k,l) := solve xs; (k,l,runs l)

/-- **An optimal chain-run certificate for an enumeration covering the poset.** Cut the
winning extension at all jumps. The
nonempty strictly increasing chains concatenate to the original witness. Every decomposition
of any linear extension into nonempty increasing consecutive blocks needs at least this many
blocks, including the empty-poset case.

Source: derived here from the ordinary linear jump objective of Cavalcante et al.,
[§1](https://arxiv.org/pdf/2209.01270v1#page=3). -/
theorem optimal_runs (xs : List P) (all : ∀ x, x ∈ xs) :
    let z := certificate xs
    z.2.1 ∈ linearExtensionLists P ∧ jumps z.2.1 = z.1 ∧ z.2.2.flatten = z.2.1 ∧
      (∀ b ∈ z.2.2, b ≠ [] ∧ b.Pairwise (· < ·)) ∧
      ∀ B : List (List P), B.flatten ∈ linearExtensionLists P →
        (∀ b ∈ B, b ≠ [] ∧ b.Pairwise (· < ·)) → z.2.2.length ≤ B.length := by
  obtain ⟨extn,cost,least⟩ := jump_number xs all; let l := (solve xs).2
  obtain ⟨flat,size,chain⟩ := runs_spec l
  refine ⟨extn,cost,flat,fun b m => ⟨(chain b m).1,runs_increasing extn m⟩,?_⟩; intro B ord block
  have low := least.2 ⟨B.flatten,ord,rfl⟩
  have hi := jumps_flatten_le B (fun b m => (block b m).2)
  by_cases zero : l = []
  · change (runs l).length ≤ _; rw [size,zero]; simp [jumps]
  · have bn : B ≠ [] := by
      rintro rfl; obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ zero
      have bad := ord.2.1 x; simp at bad
    change jumps l = _ at cost; change (runs l).length ≤ _; rw [size,ite_eq_right zero]
    have bl := List.length_pos_iff.mpr bn; omega

end Cslib.Algorithms.Lean.PosetJumps
