/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OddCycleTransversalDefs
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.FinRange

/-!
# Iterative compression for vertex deletion

Let a class of simple graphs contain the graph on no vertices and be closed under induced
subgraphs and isomorphisms. On a graph with an ordered finite vertex set and a natural-number
budget `k`, an oracle that compresses any given size-`k + 1` deletion set on a prefix to size at
most `k`, or correctly reports that no such smaller set exists, suffices to solve the full instance.
We start at the empty prefix; when inserting the next vertex into both the prefix and the deletion
set, the retained graph does not change. Failure on a prefix rules out a full solution, which
would otherwise restrict to a solution on the prefix. This also covers budget zero.

## References

* Marek Cygan, Fedor V. Fomin, Łukasz Kowalik, Daniel Lokshtanov, Dániel Marx, Marcin Pilipczuk,
  Michał Pilipczuk and Saket Saurabh, *Parameterized Algorithms*, Springer, 2015, §§4.1–4.1.1
  (pp. 79–80), for the prefix loop and the compression contract.
* Bruce Reed, Kaleigh Smith and Adrian Vetta, “Finding odd cycle transversals,” *Operations
  Research Letters* 32(4), 2004, pp. 299–301, for the odd cycle transversal application.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.IterativeCompression

open Finset SimpleGraph

variable {n : ℕ}

private def IsDeletion (good : {V : Type} → SimpleGraph V → Prop) (G : SimpleGraph (Fin n))
    (P : Finset (Fin n)) (k : ℕ) (X : Finset (Fin n)) : Prop :=
  X ⊆ P ∧ X.card ≤ k ∧ good (G.induce (↑(P \ X) : Set (Fin n)))

private def Certified (good : {V : Type} → SimpleGraph V → Prop) (G : SimpleGraph (Fin n))
    (P : Finset (Fin n)) (k : ℕ) (r : Option (Finset (Fin n))) : Prop :=
  r.elim (¬ ∃ Y, IsDeletion good G P k Y) (IsDeletion good G P k)

private def extend (k : ℕ) (compress : Finset (Fin n) → Finset (Fin n) → Option (Finset (Fin n)))
    (v : Fin n) (next : Finset (Fin n) → Finset (Fin n) → Option (Finset (Fin n)))
    (P X : Finset (Fin n)) : Option (Finset (Fin n)) :=
  if (insert v X).card ≤ k then next (insert v P) (insert v X)
  else (compress (insert v P) (insert v X)).bind (next (insert v P))

private theorem isDeletion_inter {good : {V : Type} → SimpleGraph V → Prop}
    (closed : ∀ {V W : Type} {H : SimpleGraph V} {J : SimpleGraph W}, (H ↪g J) → good J → good H)
    {G : SimpleGraph (Fin n)} {P Q Y : Finset (Fin n)} {k : ℕ}
    (hPQ : P ⊆ Q) (hY : IsDeletion good G Q k Y) : IsDeletion good G P k (Y ∩ P) := by
  obtain ⟨_, hcard, hgraph⟩ := hY
  refine ⟨inter_subset_right, (card_le_card inter_subset_left).trans hcard, ?_⟩
  rw [sdiff_inter_self_right]
  exact closed (G.induceHomOfLE (coe_subset.mpr (sdiff_subset_sdiff_left Y hPQ))) hgraph

private theorem foldr_certified {good : {V : Type} → SimpleGraph V → Prop}
    (closed : ∀ {V W : Type} {H : SimpleGraph V} {J : SimpleGraph W}, (H ↪g J) → good J → good H)
    {G : SimpleGraph (Fin n)} {k : ℕ} {compress : Finset (Fin n) → Finset (Fin n) →
      Option (Finset (Fin n))}
    (hcompress : ∀ P X, (∃ i : ℕ, P = ((List.finRange n).take i).toFinset) →
      IsDeletion good G P (k + 1) X → X.card = k + 1 → Certified good G P k (compress P X))
    (vs pre : List (Fin n)) (horder : pre ++ vs = List.finRange n)
    (X : Finset (Fin n)) (hX : IsDeletion good G pre.toFinset k X) :
    Certified good G (pre.toFinset ∪ vs.toFinset) k
      (vs.foldr (extend k compress) (fun _ Y => some Y) pre.toFinset X) := by
  induction vs generalizing pre X with
  | nil => simpa [Certified] using hX
  | cons v vs ih =>
    obtain ⟨hsub, hcard, hgraph⟩ := hX
    have hn : (pre ++ v :: vs).Nodup := by rw [horder]; exact List.nodup_finRange n
    have hv : v ∉ pre.toFinset := fun hmem =>
      (List.nodup_append.mp hn).2.2 v (List.mem_toFinset.mp hmem) v (by simp) rfl
    have hpre : (pre ++ [v]).toFinset = insert v pre.toFinset := by
      simp [List.toFinset_append]
    have horder' : (pre ++ [v]) ++ vs = List.finRange n := by
      simpa only [List.append_assoc, List.singleton_append] using horder
    have hnext (Y : Finset (Fin n)) (hY : IsDeletion good G (insert v pre.toFinset) k Y) :
        Certified good G (insert v pre.toFinset ∪ vs.toFinset) k
          (vs.foldr (extend k compress) (fun _ Z => some Z) (insert v pre.toFinset) Y) := by
      rw [← hpre]
      exact ih (pre ++ [v]) horder' Y (by simpa only [hpre] using hY)
    have hunion : insert v pre.toFinset ∪ vs.toFinset = pre.toFinset ∪ (v :: vs).toFinset := by
      rw [List.toFinset_cons, insert_union, union_insert]
    have hretained : insert v pre.toFinset \ insert v X = pre.toFinset \ X := by
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hv]
    have hsub' := insert_subset_insert v hsub
    have hgraph' : good (G.induce (↑(insert v pre.toFinset \ insert v X) : Set (Fin n))) := by
      rwa [hretained]
    simp only [List.foldr_cons, extend, ← hunion]
    split
    · exact hnext _ ⟨hsub', by assumption, hgraph'⟩
    · rename_i htooLarge
      have hup := (card_insert_le v X).trans (Nat.add_le_add_right hcard 1)
      have heq : (insert v X).card = k + 1 := by omega
      have hprefix : ∃ i : ℕ, insert v pre.toFinset = ((List.finRange n).take i).toFinset := by
        exact ⟨(pre ++ [v]).length, by rw [← horder', List.take_left, hpre]⟩
      have hc := hcompress _ _ hprefix ⟨hsub', hup, hgraph'⟩ heq
      cases hr : compress (insert v pre.toFinset) (insert v X) with
      | none =>
        rw [hr] at hc
        intro ⟨Y, hY⟩
        exact hc ⟨_, isDeletion_inter closed subset_union_left hY⟩
      | some Y =>
        rw [hr] at hc
        exact hnext Y hc

section

variable (good : {V : Type} → SimpleGraph V → Prop) (G : SimpleGraph (Fin n)) (k : ℕ)
  (empty_mem : good (⊥ : SimpleGraph (Fin 0)))
  (closed : ∀ {V W : Type} {H : SimpleGraph V} {J : SimpleGraph W}, (H ↪g J) → good J → good H)
  (compress : Finset (Fin n) → Finset (Fin n) → Option (Finset (Fin n)))
  (hcompress : ∀ (P X : Finset (Fin n)), (∃ i : ℕ, P = ((List.finRange n).take i).toFinset) →
    X ⊆ P → X.card = k + 1 → good (G.induce (↑(P \ X) : Set (Fin n))) →
    (compress P X).elim
      (¬ ∃ Y : Finset (Fin n), Y ⊆ P ∧ Y.card ≤ k ∧ good (G.induce (↑(P \ Y) : Set (Fin n))))
      (fun Y => Y ⊆ P ∧ Y.card ≤ k ∧ good (G.induce (↑(P \ Y) : Set (Fin n)))))

include hcompress in
/-- **Iterative compression.** Let `G` be a simple graph on the ordered vertices `Fin n`, `k` a
natural-number budget, and `good` a graph class containing the empty graph and closed under
induced embeddings (equivalently, under induced subgraphs and isomorphisms). Start at the empty
prefix with deletion set `∅`. Add each next vertex to both the prefix and the deletion set. Keep
the enlarged set if its size is at most `k`; otherwise call `compress P X` on the new prefix `P`
and size-`k + 1` deletion set `X`, whose removal from `P` leaves a graph in `good`. On such inputs
with `P` the set of the first `j` vertices for some `j`, the oracle must either give a deletion
set of size at most `k` in `P` leaving a graph in `good`, or correctly report that none exists.
The result contains a deletion set of size at most `k` for the full graph leaving a graph in
`good`, or certifies that none exists. Cygan et al., *Parameterized Algorithms*, §§4.1–4.1.1,
give this vertex-deletion loop and state the compression contract for positive `k`; the
empty-prefix formulation here also covers `k = 0`. -/
public def iterativeCompression :
    {r : Option (Finset (Fin n)) // r.elim
      (¬ ∃ Y : Finset (Fin n), Y.card ≤ k ∧ good (G.induce (↑Yᶜ : Set (Fin n))))
      (fun Y => Y.card ≤ k ∧ good (G.induce (↑Yᶜ : Set (Fin n))))} := by
  let r := (List.finRange n).foldr (extend k compress) (fun _ Y => some Y) ∅ ∅
  refine ⟨r, ?_⟩
  have hgraph : good (G.induce (∅ : Set (Fin n))) :=
    closed ⟨Function.Embedding.ofIsEmpty, fun {a _} => isEmptyElim a⟩ empty_mem
  have hstart : IsDeletion good G ∅ k ∅ := by
    refine ⟨empty_subset _, Nat.zero_le _, ?_⟩
    change good (G.induce (↑((∅ : Finset (Fin n)) \ ∅) : Set (Fin n)))
    rwa [sdiff_empty, coe_empty]
  have hfull : (List.finRange n).toFinset = univ := by ext v; simp
  have hr : Certified good G (∅ ∪ (List.finRange n).toFinset) k r :=
    foldr_certified (compress := compress) closed
      (fun P X hprefix h heq => hcompress P X hprefix h.1 heq h.2.2) _ [] rfl ∅ hstart
  rw [hfull, empty_union] at hr
  cases hvalue : r <;> simpa [hvalue, Certified, IsDeletion, compl_eq_univ_sdiff] using hr

/-- **Iterative compression as a fold.** For the empty-graph, closure and oracle hypotheses of
`iterativeCompression`, its option value is the fold in vertex order starting at the empty prefix
and deletion set. Each step adds the vertex to both sets and invokes the oracle only when the new
set exceeds `k`; an oracle failure stops the fold. -/
public theorem iterativeCompression_val :
    (iterativeCompression good G k empty_mem closed compress hcompress).val =
      (List.finRange n).foldr (fun v next P X =>
        if (insert v X).card ≤ k then next (insert v P) (insert v X)
        else (compress (insert v P) (insert v X)).bind (next (insert v P)))
        (fun _ Y => some Y) ∅ ∅ := by
  unfold iterativeCompression
  rfl

end

open MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal in
/-- **Iterative compression for odd cycle transversal.** For an odd cycle transversal instance
`i`, suppose that for each `P` consisting of the first `j` vertices for some `j`, and each set `X`
of exactly the budget plus one vertices of `P` whose removal leaves a bipartite graph,
`compress P X` gives a transversal of size at most the budget in `P` or correctly reports that
none exists. Then iterative compression with the class of bipartite graphs returns a set if and
only if `i` is feasible. This does not implement or bound the running time of the oracle. -/
public theorem iterativeCompression_isSome_iff_oddCycleTransversalFeasible
    (i : OddCycleTransversalInstance)
    (compress : Finset (Fin i.1) → Finset (Fin i.1) → Option (Finset (Fin i.1)))
    (hcompress : ∀ (P X : Finset (Fin i.1)), (∃ j : ℕ, P = ((List.finRange i.1).take j).toFinset) →
      X ⊆ P → X.card = i.2.2 + 1 → ((Graph i).induce (↑(P \ X) : Set (Fin i.1))).IsBipartite →
      (compress P X).elim
        (¬ ∃ Y : Finset (Fin i.1), Y ⊆ P ∧ Y.card ≤ i.2.2 ∧
          ((Graph i).induce (↑(P \ Y) : Set (Fin i.1))).IsBipartite)
        (fun Y => Y ⊆ P ∧ Y.card ≤ i.2.2 ∧
          ((Graph i).induce (↑(P \ Y) : Set (Fin i.1))).IsBipartite)) :
    (iterativeCompression (fun H => H.IsBipartite) (Graph i) i.2.2 (Colorable.of_isEmpty 2)
      (fun f h => Colorable.of_hom f.toHom h) compress hcompress).val.isSome ↔
        OddCycleTransversalFeasible i := by
  generalize iterativeCompression (fun H => H.IsBipartite) (Graph i) i.2.2
    (Colorable.of_isEmpty 2) (fun f h => Colorable.of_hom f.toHom h) compress hcompress = r
  obtain ⟨r, h⟩ := r
  cases r with
  | none => simpa [OddCycleTransversalFeasible] using h
  | some Y => exact ⟨fun _ => ⟨Y, h⟩, fun _ => rfl⟩

end Cslib.Algorithms.Lean.IterativeCompression
