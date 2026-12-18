/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

/-!
# Greedy edge colouring of finite hypergraphs

Colour the edges of a finite hypergraph one at a time along an ordering, giving each edge a colour
that none of its already coloured neighbours carries and that avoids a set of forbidden colours of
its own. This succeeds whenever every edge has fewer than `k` constraints when its turn comes:
forbidden colours plus already coloured edges that it meets.

The colouring may start from a proper colouring of a subhypergraph `H₀`, which it keeps; this is
the form in which D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus use greedy colouring in
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618.

## Main results

* `exists_extension_of_rank`: the pre-coloured list-colouring form, with the order given by a
  rank function that is injective on the new edges.
* `exists_extension_of_list`: the same, with the order given by a list without duplicates.
* `edgeColorable_of_rank`, `edgeColorable_of_list`: if every edge meets fewer than `k` earlier
  edges, the hypergraph is `k`-edge-colourable.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

/-- One greedy step: a proper colouring of `H₀` extends to `insert e H₀`, keeping its values on
`H₀`, with a colour of `e` outside `F`, when `F` and the neighbours of `e` in `H₀` together
account for fewer than `k` colours. -/
private theorem IsProperEdgeColoring.exists_update {k : ℕ} {H₀ : Finset (Finset V)}
    {c : Finset V → Fin k} (hc : IsProperEdgeColoring H₀ c) {e : Finset V} (he : e ∉ H₀)
    (F : Finset (Fin k)) (hroom : #F + #(H₀.filter fun f => (e ∩ f).Nonempty) < k) :
    ∃ x : Fin k, x ∉ F ∧ IsProperEdgeColoring (insert e H₀) (Function.update c e x) := by
  set N := H₀.filter fun f => (e ∩ f).Nonempty
  have hcard : #(F ∪ N.image c) < #(univ : Finset (Fin k)) := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) hroom
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hcard
  rw [mem_union, not_or] at hx
  refine ⟨x, hx.1, ?_⟩
  have hval : ∀ f ∈ H₀, Function.update c e x f = c f := fun f hf =>
    Function.update_of_ne (fun h : f = e => he (h ▸ hf)) _ _
  have hnb : ∀ f ∈ H₀, (e ∩ f).Nonempty → c f ≠ x := fun f hf hef h =>
    hx.2 (mem_image.2 ⟨f, mem_filter.2 ⟨hf, hef⟩, h⟩)
  intro f hf g hg hfg hint
  rw [mem_insert] at hf hg
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact absurd (hf.trans hg.symm) hfg
  · rw [hf, Function.update_self, hval g hg]
    exact (hnb g hg (hf ▸ hint)).symm
  · rw [hg, Function.update_self, hval f hf]
    exact hnb f hf (by rw [inter_comm]; exact hg ▸ hint)
  · rw [hval f hf, hval g hg]
    exact hc f hf g hg hfg hint

/-- **Greedy extension of an edge colouring along a rank function.** Let $V$ be a type,
$k \in \mathbb{N}$, and let $H_0$ and $D$ be disjoint finite hypergraphs on $V$. Let $c_0$ colour
the edges of $H_0$ properly with colours in $[k] = \{0, \dots, k-1\}$, let $r$ be a map from the
finite subsets of $V$ to a linearly ordered set that is injective on $D$, and assign to every finite
subset $e \subseteq V$ a set $F(e) \subseteq [k]$ of forbidden colours. Suppose that every $e \in D$
satisfies

$$|F(e)| + \bigl|\{f \in H_0 \cup \{f' \in D : r(f') < r(e)\} :
e \cap f \ne \emptyset\}\bigr| < k.$$

Then some proper edge colouring $c$ of $H_0 \cup D$ with colours in $[k]$ agrees with $c_0$ on
$H_0$ and satisfies $c(e) \notin F(e)$ for every $e \in D$.

This result is derived here. -/
theorem exists_extension_of_rank {k : ℕ} {α : Type*} [LinearOrder α] (H₀ D : Finset (Finset V))
    (c₀ : Finset V → Fin k) (hc₀ : IsProperEdgeColoring H₀ c₀) (hD : Disjoint H₀ D)
    (r : Finset V → α) (hr : Set.InjOn r D) (F : Finset V → Finset (Fin k))
    (hroom : ∀ e ∈ D, #(F e) +
      #((H₀ ∪ D.filter fun f => r f < r e).filter fun f => (e ∩ f).Nonempty) < k) :
    ∃ c : Finset V → Fin k, (∀ e ∈ H₀, c e = c₀ e) ∧ IsProperEdgeColoring (H₀ ∪ D) c ∧
      ∀ e ∈ D, c e ∉ F e := by
  induction D using Finset.induction_on_max_value r with
  | empty => exact ⟨c₀, fun _ _ => rfl, by simpa using hc₀, by simp⟩
  | insert a s ha hmax ih =>
    have has : a ∉ H₀ := fun h => disjoint_left.1 hD h (mem_insert_self a s)
    obtain ⟨c, hagree, hc, hF⟩ := ih (disjoint_of_subset_right (subset_insert a s) hD)
      (hr.mono (by simp)) fun e he => by
        refine lt_of_le_of_lt (Nat.add_le_add_left (card_le_card ?_) _)
          (hroom e (mem_insert_of_mem he))
        exact filter_subset_filter _ (union_subset_union_right
          (filter_subset_filter _ (subset_insert a s)))
    have hsub : ((H₀ ∪ s).filter fun f => (a ∩ f).Nonempty) ⊆
        (H₀ ∪ (insert a s).filter fun f => r f < r a).filter fun f => (a ∩ f).Nonempty := by
      intro f hf
      simp only [mem_filter, mem_union, mem_insert] at hf ⊢
      refine ⟨?_, hf.2⟩
      rcases hf.1 with hf' | hf'
      · exact Or.inl hf'
      · refine Or.inr ⟨Or.inr hf', lt_of_le_of_ne (hmax f hf') fun h => ha ?_⟩
        rwa [hr (mem_insert_of_mem hf') (mem_insert_self a s) h] at hf'
    obtain ⟨x, hxF, hx⟩ := hc.exists_update (fun h => (mem_union.1 h).elim has ha) (F a)
      (lt_of_le_of_lt (Nat.add_le_add_left (card_le_card hsub) _) (hroom a (mem_insert_self a s)))
    refine ⟨Function.update c a x, fun e he => ?_, ?_, fun e he => ?_⟩
    · rw [Function.update_of_ne (fun h : e = a => has (h ▸ he)), hagree e he]
    · rwa [union_insert]
    · rcases mem_insert.1 he with rfl | he
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (fun h : e = a => ha (h ▸ he))]
        exact hF e he

/-- **Greedy extension of an edge colouring along a list.** Let $V$ be a type, $k \in \mathbb{N}$,
and assign to every finite subset $e \subseteq V$ a set $F(e) \subseteq [k] = \{0, \dots, k-1\}$ of
forbidden colours. Let $H_0$ be a finite hypergraph on $V$ with a proper edge colouring $c_0$ in
$[k]$, and let $l_0, \dots, l_{m-1}$ be pairwise distinct finite subsets of $V$, none of them in
$H_0$. Suppose that for every $i < m$

$$|F(l_i)| + \bigl|\{f \in H_0 \cup \{l_0, \dots, l_{i-1}\} :
l_i \cap f \ne \emptyset\}\bigr| < k.$$

Then some proper edge colouring $c$ of $H_0 \cup \{l_0, \dots, l_{m-1}\}$ with colours in $[k]$
agrees with $c_0$ on $H_0$ and satisfies $c(l_i) \notin F(l_i)$ for every $i < m$.

This result is derived here. -/
theorem exists_extension_of_list {k : ℕ} (F : Finset V → Finset (Fin k)) :
    ∀ (l : List (Finset V)) (H₀ : Finset (Finset V)) (c₀ : Finset V → Fin k),
      IsProperEdgeColoring H₀ c₀ → l.Nodup → (∀ e ∈ l, e ∉ H₀) →
      (∀ (i : ℕ) (hi : i < l.length),
        #(F l[i]) + #((H₀ ∪ (l.take i).toFinset).filter fun f => (l[i] ∩ f).Nonempty) < k) →
      ∃ c : Finset V → Fin k, (∀ e ∈ H₀, c e = c₀ e) ∧
        IsProperEdgeColoring (H₀ ∪ l.toFinset) c ∧ ∀ e ∈ l, c e ∉ F e := by
  intro l
  induction l with
  | nil => exact fun H₀ c₀ hc₀ _ _ _ => ⟨c₀, fun _ _ => rfl, by simpa using hc₀, by simp⟩
  | cons e l ih =>
    intro H₀ c₀ hc₀ hnd hdisj hroom
    have he : e ∉ H₀ := hdisj e List.mem_cons_self
    have hel : e ∉ l := (List.nodup_cons.1 hnd).1
    have h0 := hroom 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.toFinset_nil, union_empty] at h0
    obtain ⟨x, hxF, hx⟩ := hc₀.exists_update he (F e) h0
    obtain ⟨c, hagree, hc, hF⟩ := ih (insert e H₀) _ hx (List.nodup_cons.1 hnd).2
      (fun f hf hf' => (mem_insert.1 hf').elim (fun h => hel (h ▸ hf))
        (hdisj f (List.mem_cons_of_mem e hf)))
      fun i hi => by
        have := hroom (i + 1) (by simpa using hi)
        simpa [List.take_succ_cons, union_insert, insert_union] using this
    refine ⟨c, fun f hf => ?_, ?_, fun f hf => ?_⟩
    · rw [hagree f (mem_insert_of_mem hf), Function.update_of_ne (fun h : f = e => he (h ▸ hf))]
    · simpa [union_insert, insert_union] using hc
    · rcases List.mem_cons.1 hf with rfl | hf
      · rw [hagree f (mem_insert_self f H₀), Function.update_self]
        exact hxF
      · exact hF f hf

/-- **Greedy edge colouring along a rank function.** Let $H$ be a finite hypergraph on a type $V$,
let $k \ge 1$, and let $r$ be a map from the finite subsets of $V$ to a linearly ordered set that is
injective on $H$. If every edge $e \in H$ meets fewer than $k$ edges $f \in H$ with $r(f) < r(e)$,
then $H$ is $k$-edge-colourable.

This result is derived here. -/
theorem edgeColorable_of_rank {k : ℕ} (hk : 0 < k) {α : Type*} [LinearOrder α]
    (H : Finset (Finset V)) (r : Finset V → α) (hr : Set.InjOn r H)
    (hroom : ∀ e ∈ H, #(H.filter fun f => r f < r e ∧ (e ∩ f).Nonempty) < k) :
    EdgeColorable H k := by
  obtain ⟨c, -, hc, -⟩ := exists_extension_of_rank ∅ H (fun _ => ⟨0, hk⟩)
    (by simp [IsProperEdgeColoring]) (disjoint_empty_left H) r hr (fun _ => ∅) fun e he => by
      simpa [filter_filter] using hroom e he
  exact ⟨c, by simpa using hc⟩

/-- **Greedy edge colouring along a list.** Let $H$ be a finite hypergraph on a type $V$, let
$k \ge 1$, and let $l_0, \dots, l_{m-1}$ list the edges of $H$, each exactly once. If every $l_i$
meets fewer than $k$ of the earlier edges $l_0, \dots, l_{i-1}$, then $H$ is $k$-edge-colourable.

This result is derived here. -/
theorem edgeColorable_of_list {k : ℕ} (hk : 0 < k) (H : Finset (Finset V))
    (l : List (Finset V)) (hnd : l.Nodup) (hl : l.toFinset = H)
    (hroom : ∀ (i : ℕ) (hi : i < l.length),
      #((l.take i).toFinset.filter fun f => (l[i] ∩ f).Nonempty) < k) :
    EdgeColorable H k := by
  obtain ⟨c, -, hc, -⟩ := exists_extension_of_list (fun _ => ∅) l ∅ (fun _ => ⟨0, hk⟩)
    (by simp [IsProperEdgeColoring]) hnd (by simp) fun i hi => by simpa using hroom i hi
  exact ⟨c, by simpa [← hl] using hc⟩

end MathlibExt.Combinatorics.LinearHypergraph
