/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Data.Finset.Basic

/-!
# Least supports of finitely supported stencil outputs

An input site is essential when changing only that site can change the output. Every
sufficient read set contains all essential sites. If any finite read set suffices, the
essential sites themselves suffice, so they form the least read set. The finite hypothesis
matters: invariance under each single-site change does not imply invariance under infinitely
many changes at once.
-/

@[expose] public section

namespace MathlibExt.Numerical

variable {ι V O : Type*}

/-- Input sites at which a single-site change can alter the output. -/
def essentialSites (F : (ι → V) → O) : Set ι :=
  {i | ∃ u v : ι → V, (∀ j, j ≠ i → u j = v j) ∧ F u ≠ F v}

/-- Any sufficient read set contains every essential site. -/
theorem essentialSites_subset {F : (ι → V) → O} {s : Set ι} (h : DependsOn F s) :
    essentialSites F ⊆ s := by
  rintro i ⟨u, v, hagree, hne⟩
  by_contra hi
  apply hne
  apply h
  intro j hj
  apply hagree j
  rintro rfl
  exact hi hj

private theorem eq_of_agree_off_finset (F : (ι → V) → O) (s : Finset ι) :
    ∀ u v : ι → V, (∀ j, j ∉ s → u j = v j) →
      (∀ j ∈ essentialSites F, u j = v j) → F u = F v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro u v hoff _
    exact congrArg F (funext fun j => hoff j (Finset.notMem_empty j))
  | @insert i s _ ih =>
    intro u v hoff hess
    let z : ι → V := Function.update u i (v i)
    have hz (j : ι) (hj : j ≠ i) : z j = u j := Function.update_of_ne hj (v i) u
    have hzi : z i = v i := Function.update_self i (v i) u
    have hfirst : F u = F z := by
      by_contra hne
      have hei : i ∈ essentialSites F := ⟨u, z, fun j hj => (hz j hj).symm, hne⟩
      apply hne
      apply congrArg F
      funext j
      by_cases he : j = i
      · subst j
        exact (hess i hei).trans hzi.symm
      · exact (hz j he).symm
    refine hfirst.trans (ih z v ?_ ?_)
    · intro j hj
      by_cases he : j = i
      · subst j
        exact hzi
      · exact (hz j he).trans (hoff j (fun h => (Finset.mem_insert.mp h).elim he hj))
    · intro j hj
      by_cases he : j = i
      · subst j
        exact hzi
      · exact (hz j he).trans (hess j hj)

/-- If some finite set of reads suffices, then agreement at just the essential sites suffices. -/
theorem dependsOn_essentialSites {F : (ι → V) → O} {s : Finset ι}
    (h : DependsOn F (s : Set ι)) : DependsOn F (essentialSites F) := by
  classical
  intro u v huv
  let z (j : ι) := if j ∈ s then v j else u j
  have huz : F u = F z := by
    apply eq_of_agree_off_finset F s u z
    · intro j hj
      exact (ite_eq_right hj).symm
    · intro j hj
      have hjs : j ∈ s := essentialSites_subset h hj
      exact (huv j hj).trans (ite_eq_left hjs).symm
  exact huz.trans (h fun j hj => ite_eq_left hj)

/-- For an output with a finite read set, all sufficient sets are exactly the supersets of its
essential sites. The comparison set need not itself be finite. -/
theorem dependsOn_iff_essentialSites_subset {F : (ι → V) → O} {s : Finset ι}
    (h : DependsOn F (s : Set ι)) (t : Set ι) : DependsOn F t ↔ essentialSites F ⊆ t :=
  ⟨essentialSites_subset, fun ht => (dependsOn_essentialSites h).mono ht⟩

/-- A site-dependent stencil with specified finite read sets has a canonical least read set
at each output site: the sites that can individually change that output. -/
theorem stencil_reads_iff (step : (ι → V) → ι → O) (reads : ι → Finset ι)
    (h : ∀ j, DependsOn (fun u => step u j) (reads j : Set ι)) (j : ι) (t : Set ι) :
    DependsOn (fun u => step u j) t ↔ essentialSites (fun u => step u j) ⊆ t :=
  dependsOn_iff_essentialSites_subset (h j) t

end MathlibExt.Numerical
