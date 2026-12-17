/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.HamPathDetours

/-!
# The ends of Sipser's HAMPATH graph

In Sipser's HAMPATH graph `toHam φ` the source, the top of diamond `0`, has no incoming arc, and
the target, the top of diamond `k` for `k` distinct variables, has no outgoing arc
(`hamEdges_not_to_source`, `hamEdges_not_from_target`). So a simple path through all vertices
starts at the source and ends at the target, and the graph has a Hamiltonian path from the
source to the target exactly when some path visits every vertex once
(`exists_isHamPath_toHam_iff`).
-/

@[expose] public section

namespace Cslib.Complexity.Karp

open Cslib.CookLevin Cslib.Logic.LegacyPL

/-- **No arc enters the source of Sipser's graph.** For a CNF formula $\varphi$ with $m$ clauses,
no arc of Sipser's HAMPATH construction ends at the top $T_0 = m$ of diamond $0$. -/
theorem hamEdges_not_to_source (φ : CNF) (u : ℕ) : (u, hpT φ.length 0) ∉ hamEdges φ := by
  intro h
  obtain ⟨i, -, hc⟩ := hamEdges_cases h
  have h1 := le_hpT φ.length i
  have h2 := hpT_succ φ.length i
  rw [hpT_zero] at hc
  simp only [hpR] at hc
  rcases hc with ⟨-, hv | hv⟩ | ⟨-, hv⟩ | ⟨l, -, ⟨-, hv⟩ | ⟨-, hv⟩⟩ |
    ⟨j, hj, ⟨-, hv⟩ | ⟨-, hv | hv⟩⟩ <;> omega

/-- **No arc leaves the target of Sipser's graph.** For a CNF formula $\varphi$ with $m$ clauses
and $k$ distinct variables, no arc of Sipser's HAMPATH construction starts at the top $T_k$ of
diamond $k$. -/
theorem hamEdges_not_from_target (φ : CNF) (v : ℕ) :
    (hpT φ.length (hamVars φ).length, v) ∉ hamEdges φ := by
  intro h
  obtain ⟨i, hi, hc⟩ := hamEdges_cases h
  have h1 := le_hpT φ.length i
  have h2 := hpT_succ φ.length i
  have h3 : hpT φ.length (i + 1) ≤ hpT φ.length (hamVars φ).length :=
    hpT_mono (Nat.succ_le_of_lt hi)
  have h4 := le_hpT φ.length (hamVars φ).length
  simp only [hpR] at hc
  rcases hc with ⟨hu, -⟩ | ⟨hu | hu, -⟩ | ⟨l, hl, ⟨hu, -⟩ | ⟨hu, -⟩⟩ |
    ⟨j, hj, ⟨hu | hu, -⟩ | ⟨hu, -⟩⟩ <;> omega

/-- **A spanning duplicate-free list contains every vertex.** A duplicate-free list of $n$
natural numbers below $n$ contains every $v < n$. -/
theorem mem_of_nodup_of_length {p : List ℕ} {n : ℕ} (hnd : p.Nodup) (hlen : p.length = n)
    (hlt : ∀ v ∈ p, v < n) {v : ℕ} (hv : v < n) : v ∈ p := by
  by_contra h
  have hsub : p.toFinset ⊆ (Finset.range n).erase v := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_erase.2 ⟨fun e => h (e ▸ hx), Finset.mem_range.2 (hlt x hx)⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem (Finset.mem_range.2 hv),
    Finset.card_range] at hcard
  omega

/-- **A chain entry other than the head has a predecessor.** If consecutive entries of a list
are related by $R$ and $x$ is an entry other than the head, then $R(y, x)$ for some $y$. -/
theorem exists_rel_of_mem_of_ne_head {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {x : α}, l.IsChain R → x ∈ l → l.head? ≠ some x → ∃ y, R y x
  | [], _, _, h, _ => by simp at h
  | [a], x, _, h, hne => by
      rw [List.mem_singleton] at h
      subst h
      simp at hne
  | a :: b :: l, x, hc, h, hne => by
      rw [List.isChain_cons_cons] at hc
      have hxa : x ≠ a := fun e => hne (by simp [e])
      have h' : x ∈ b :: l := (List.mem_cons.1 h).resolve_left hxa
      by_cases hb : x = b
      · exact ⟨a, by rw [hb]; exact hc.1⟩
      · refine exists_rel_of_mem_of_ne_head hc.2 h' ?_
        simp only [List.head?_cons, ne_eq, Option.some.injEq]
        exact fun e => hb e.symm

/-- **A chain entry other than the last has a successor.** If consecutive entries of a list are
related by $R$ and $x$ is an entry other than the last, then $R(x, y)$ for some $y$. -/
theorem exists_rel_of_mem_of_ne_getLast {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {x : α}, l.IsChain R → x ∈ l → l.getLast? ≠ some x → ∃ y, R x y
  | [], _, _, h, _ => by simp at h
  | [a], x, _, h, hne => by
      rw [List.mem_singleton] at h
      subst h
      simp at hne
  | a :: b :: l, x, hc, h, hne => by
      rw [List.isChain_cons_cons] at hc
      by_cases hxa : x = a
      · exact ⟨b, by rw [hxa]; exact hc.1⟩
      · have h' : x ∈ b :: l := (List.mem_cons.1 h).resolve_left hxa
        exact exists_rel_of_mem_of_ne_getLast hc.2 h' (by rwa [List.getLast?_cons_cons] at hne)

/-- **Hamiltonian paths of Sipser's graph are its spanning simple paths.** Let $\varphi$ be a CNF
formula with $m$ clauses and $k$ distinct variables, and let $n = T_k + 1$ be the number of
vertices of Sipser's HAMPATH graph for $\varphi$. The graph has a Hamiltonian path from $T_0$ to
$T_k$ if and only if some duplicate-free list of $n$ vertices below $n$ has an arc between every
two consecutive entries: since no arc enters $T_0$ and none leaves $T_k$, such a list starts at
$T_0$ and ends at $T_k$. -/
theorem exists_isHamPath_toHam_iff (φ : CNF) :
    (∃ p, IsHamPath (hpT φ.length (hamVars φ).length + 1) (hamEdges φ)
      (hpT φ.length 0) (hpT φ.length (hamVars φ).length) p) ↔
    ∃ p : List ℕ, p.Nodup ∧ p.length = hpT φ.length (hamVars φ).length + 1 ∧
      (∀ v ∈ p, v < hpT φ.length (hamVars φ).length + 1) ∧
      p.IsChain (Path.arc (hpT φ.length (hamVars φ).length + 1) (hamEdges φ)) := by
  constructor
  · rintro ⟨p, hnd, hlen, hlt, -, -, hc⟩
    exact ⟨p, hnd, hlen, hlt, hc⟩
  · rintro ⟨p, hnd, hlen, hlt, hc⟩
    refine ⟨p, hnd, hlen, hlt, ?_, ?_, hc⟩
    · by_contra hne
      have h0 : hpT φ.length 0 ≤ hpT φ.length (hamVars φ).length :=
        hpT_mono (Nat.zero_le _)
      have hs : hpT φ.length 0 ∈ p := mem_of_nodup_of_length hnd hlen hlt (by omega)
      obtain ⟨y, hy, -⟩ := exists_rel_of_mem_of_ne_head hc hs hne
      exact hamEdges_not_to_source φ y hy
    · by_contra hne
      have ht : hpT φ.length (hamVars φ).length ∈ p :=
        mem_of_nodup_of_length hnd hlen hlt (by omega)
      obtain ⟨y, hy, -⟩ := exists_rel_of_mem_of_ne_getLast hc ht hne
      exact hamEdges_not_from_target φ y hy

end Cslib.Complexity.Karp
