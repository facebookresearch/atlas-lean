/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.MeetOverAllPathsModel
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Order.Bounds.Basic
import CSLibExt.Languages.StaticAnalysis.WorkList
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.WellFounded

/-!
# The meet-over-all-paths solution versus the fixed-point solution

For a finite control-flow graph reachable from a predecessor-free entry, monotone node
transfers on a lattice with well-founded strict order in both directions give a path-based
solution below the least solution of the forward equations. If every transfer preserves
binary joins, those solutions coincide. The latter proof uses nonempty finite joins even
when the graph has infinitely many finite paths.

## References

- Andrew C. Myers, *The Meet-Over-Paths Criterion*, CS 4120 lecture notes, Cornell University,
  Spring 2022, “Dataflow solution”, “Meet-over-paths solution” and “Distributivity”.
  https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/mop/index.html
-/

public section

namespace Cslib.StaticAnalysis

open Function Relation Cslib.Semantics.Rewriting

variable {N L : Type*}

-- A maximal nonempty finite join absorbs every element of the set: otherwise adjoining
-- that element gives a strictly larger finite join.
private theorem exists_finset_isLUB [SemilatticeSup L] [WellFoundedGT L] {S : Set L}
    (hS : S.Nonempty) : ∃ (t : Finset L) (ht : t.Nonempty), (↑t : Set L) ⊆ S ∧
      IsLUB S (t.sup' ht id) := by
  classical
  let J : Set L := {a | ∃ (t : Finset L) (ht : t.Nonempty), (↑t : Set L) ⊆ S ∧ a = t.sup' ht id}
  have hJ : J.Nonempty := by
    obtain ⟨a, ha⟩ := hS
    exact ⟨a, {a}, Finset.singleton_nonempty _, by simpa, by simp⟩
  obtain ⟨a, ⟨t, ht, hsub, rfl⟩, hmax⟩ := wellFounded_gt.has_min J hJ
  refine ⟨t, ht, hsub, ?_, fun b hb => Finset.sup'_le ht id fun x hx => hb (hsub hx)⟩
  intro x hx
  by_contra h
  have hinsert : (↑(insert x t) : Set L) ⊆ S := by
    simpa only [Finset.coe_insert, Set.insert_subset_iff] using And.intro hx hsub
  apply hmax _ ⟨insert x t, Finset.insert_nonempty _ _, hinsert, rfl⟩
  rw [Finset.sup'_insert ht id]
  exact lt_of_le_not_ge le_sup_right fun hle => h (le_sup_left.trans hle)

private theorem exists_least_workList_solution [Finite N] [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] (F : (N → L) →o (N → L)) (ι : L) :
    ∃ mfp, IsLeast (fixedPoints F) mfp := by
  classical
  let : Fintype N := Fintype.ofFinite N
  obtain ⟨b, -, hb⟩ := wellFounded_lt.has_min (Set.univ : Set L) ⟨ι, Set.mem_univ _⟩
  let : OrderBot L :=
    { bot := b
      bot_le := fun x => calc
        b = b ⊓ x := (eq_of_le_of_not_lt inf_le_left (hb _ (Set.mem_univ _))).symm
        _ ≤ x := inf_le_right }
  obtain ⟨hsn, hleast⟩ := WorkList.sn_and_isLeast_fixedPoints F (fun _ => Finset.univ) (by simp)
  obtain ⟨t, ht⟩ := normalizable_iff_exists_normalForm.mp hsn.normalizable
  exact ⟨t.1, (hleast t ht).2⟩

/-- **The meet-over-all-paths solution versus the fixed-point solution.** Let `g` be a finite
control-flow graph, with every node reachable from an entry `s` that has no predecessors.
Let `L` be a lattice whose strict order is well-founded in both directions (as for a lattice
of finite height), `f n` a monotone transfer at each node, and `ι` the input at the entry.
There exist a least fixed point `mfp` of the forward map and a vector `mop` whose value at
each node is the least upper bound of the values of all finite paths from `s` to that node.
The forward map uses `f s ι` at the entry and applies `f n` to the nonempty predecessor join
elsewhere; a path applies the transfers at all its nodes, including `s` on the zero-edge path.
Then `mop ≤ mfp` pointwise, with equality if every transfer preserves binary joins. Applied
to the order dual, this gives the meet convention with a greatest fixed point.
(Andrew C. Myers, *The Meet-Over-Paths Criterion*, “Dataflow solution”, “Meet-over-paths
solution” and “Distributivity”.) -/
theorem meet_over_all_paths_le_fixed_point [Fintype N] [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] (g : LTS N Unit) (s : N) (f : N → L →o L) (ι : L)
    (hentry : ∀ p, ¬ g.Tr p () s) (hreach : ∀ n, g.CanReach s n) :
    ∃ mfp mop : N → L, IsLeast (fixedPoints (forwardMap g s f ι hreach)) mfp ∧
      (∀ n, IsLUB (pathValues g s (fun j x => f j x) ι n) (mop n)) ∧
      mop ≤ mfp ∧ ((∀ n x y, f n (x ⊔ y) = f n x ⊔ f n y) → mop = mfp) := by
  classical
  let F := forwardMap g s f ι hreach
  let V := pathValues g s (fun j x => f j x) ι
  obtain ⟨mfp, hmfp⟩ := exists_least_workList_solution F ι
  have hfinite (n : N) : ∃ (t : Finset L) (ht : t.Nonempty), (↑t : Set L) ⊆ V n ∧
      IsLUB (V n) (t.sup' ht id) := by
    obtain ⟨ss, k, hs, hn, hr⟩ := LTS.exists_finiteRun_of_canReach (hreach n)
    exact exists_finset_isLUB ⟨_, ss, k, hs, hn, hr, rfl⟩
  choose t ht hsub hlub using hfinite
  let mop (n : N) := (t n).sup' (ht n) id
  have hfix : F mfp = mfp := hmfp.1
  have hrun_le (ss : ℕ → N) (hs : ss 0 = s) (k : ℕ) (hr : g.FiniteRun ss k) :
      pathValue (fun j x => f j x) ι ss k ≤ mfp (ss k) := by
    induction k with
    | zero =>
      rw [pathValue, hs, ← congrFun hfix s, forwardMap_entry]
    | succ k ih =>
      obtain ⟨⟨⟩, he⟩ := hr k k.lt_succ_self
      have hn : ss (k + 1) ≠ s := fun h => hentry _ (h ▸ he)
      have hmem := mem_predecessors.mpr he
      rw [pathValue, ← congrFun hfix (ss (k + 1)), forwardMap_of_ne f ι hreach _ hn]
      exact (f _).monotone ((ih (LTS.finiteRun_mono hr k.le_succ)).trans (Finset.le_sup' mfp hmem))
  have hle : mop ≤ mfp := by
    intro n
    apply (hlub n).2
    rintro v ⟨ss, k, hs, rfl, hr, rfl⟩
    exact hrun_le ss hs k hr
  refine ⟨mfp, mop, hmfp, hlub, hle, fun hdistrib => le_antisymm hle (hmfp.2 ?_)⟩
  change F mop = mop
  funext n
  by_cases hn : n = s
  · subst n
    rw [forwardMap_entry]
    apply IsLUB.unique _ (hlub s)
    change IsLUB (pathValues g s (fun j x => f j x) ι s) (f s ι)
    rw [pathValues_entry _ _ _ _ hentry]
    exact isLUB_singleton
  · rw [forwardMap_of_ne f ι hreach mop hn]
    apply le_antisymm
    · rw [Finset.apply_sup'_eq_sup'_comp _ (f n) (hdistrib n)]
      refine Finset.sup'_le _ _ (fun p hp => ?_)
      have he := mem_predecessors.mp hp
      change f n ((t p).sup' (ht p) id) ≤ mop n
      rw [Finset.apply_sup'_eq_sup'_comp _ (f n) (hdistrib n)]
      refine Finset.sup'_le _ _ fun w hw => (hlub n).1 ?_
      exact (mem_pathValues_of_ne _ ι hn).2 ⟨p, he, w, hsub p hw, rfl⟩
    · apply (hlub n).2
      intro v hv
      obtain ⟨p, he, w, hw, rfl⟩ := (mem_pathValues_of_ne _ ι hn).1 hv
      exact (f n).monotone (((hlub p).1 hw).trans (Finset.le_sup' mop (mem_predecessors.mpr he)))

end Cslib.StaticAnalysis
