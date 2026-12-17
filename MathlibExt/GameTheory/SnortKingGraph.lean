/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.StrongGridOpposability
public import MathlibExt.GameTheory.SnortAlmostOppositionStrategy
import Mathlib.Data.Fin.VecNotation

/-!
# Peaceable Kings

The first player wins Snort on the king's graph of an $n \times m$ board with $n, m \ge 1$. The
king's graph is the strong product of two paths, strong grids are almost opposable, and the first
player wins Snort on every almost opposable graph.

## Main results

- `MetaMathlibExt.snortFirstPlayerWins_kingGraph`: the first player wins Snort on the king's graph
  of every board with at least one row and one column.

## Implementation notes

The proof carries `isAlmostOpposable_strongGrid` along an isomorphism from `kingGraph n m` to
`strongGrid ![n, m]` and then applies `snortFirstPlayerWins_of_isAlmostOpposable`. Private helpers
carry opposability and almost opposability back along a graph isomorphism.

## References

- [R. Ashmore, B. A. Austin, A. M. Davies, D. Dyer and W. Kellough, *On graph automorphisms related
  to Snort* (Lemma 4.2, p. 15; Corollary 4.5, p. 17; Theorem 5.1, p. 23)][ashmore2025snort]
-/

namespace MetaMathlibExt

@[expose] public section

/-- **King's graph.** For natural numbers $n$ and $m$, the king's graph of the $n \times m$
board is the simple graph whose vertices are the pairs $(i, j)$ with $0 \le i < n$ and
$0 \le j < m$, in which two distinct pairs $(i, j)$ and $(i', j')$ are adjacent when
$|i - i'| \le 1$ and $|j - j'| \le 1$.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 5. -/
def kingGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) :=
  SimpleGraph.fromRel fun x y => |(x.1 : ℤ) - y.1| ≤ 1 ∧ |(x.2 : ℤ) - y.2| ≤ 1

instance instDecidableRelProdFinAdjKingGraph (n m : ℕ) : DecidableRel (kingGraph n m).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ _))

end

-- An opposition carries back along a graph isomorphism.
private theorem isOpposable_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsOpposable H) : IsOpposable G := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(e.trans f).trans e.symm, fun v => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hf (e v)
  simp only [RelIso.trans_apply, RelIso.apply_symm_apply, h1, RelIso.symm_apply_apply]
  refine ⟨trivial, fun h => h2 ?_, fun h => h3 ?_⟩
  · have := congrArg e h
    rwa [RelIso.apply_symm_apply] at this
  · have := e.map_adj_iff.2 h
    rwa [RelIso.apply_symm_apply] at this

-- Almost opposability carries back along a graph isomorphism.
private theorem isAlmostOpposable_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsAlmostOpposable H) : IsAlmostOpposable G := by
  obtain ⟨u, S, hu, hS, hopp⟩ := h
  refine ⟨e.symm u, e ⁻¹' S, by simpa using hu, fun x hx => ?_, ?_⟩
  · rcases hS hx with h | h
    · left
      rw [← h, RelIso.symm_apply_apply]
    · right
      rw [SimpleGraph.mem_neighborSet] at h ⊢
      rw [← e.map_adj_iff, RelIso.apply_symm_apply]
      exact h
  · refine isOpposable_of_iso ?_ hopp
    exact
      { toEquiv := e.toEquiv.subtypeEquiv fun x => by simp
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
            Equiv.subtypeEquiv_apply, RelIso.coe_fn_toEquiv]
          exact e.map_adj_iff }

private theorem kingGraph_adj_iff {n m : ℕ} {x y : Fin n × Fin m} :
    (kingGraph n m).Adj x y ↔
      x ≠ y ∧ (x.1 : ℕ) ≤ y.1 + 1 ∧ (y.1 : ℕ) ≤ x.1 + 1 ∧ (x.2 : ℕ) ≤ y.2 + 1 ∧
        (y.2 : ℕ) ≤ x.2 + 1 := by
  change (x ≠ y ∧ (_ ∨ _)) ↔ _
  refine and_congr_right fun _ => ?_
  simp only [abs_sub_le_iff]
  omega

private theorem strongGrid_two_adj_iff {n m : ℕ} {x y : (i : Fin 2) → Fin (![n, m] i)} :
    (strongGrid ![n, m]).Adj x y ↔ x ≠ y ∧ ∀ i, (x i : ℕ) ≤ y i + 1 ∧ (y i : ℕ) ≤ x i + 1 := by
  change (x ≠ y ∧ (_ ∨ _)) ↔ _
  exact and_congr_right fun _ => ⟨fun h => h.elim id fun h i => (h i).symm, Or.inl⟩

-- A square of the board as a point of the two-dimensional grid.
private def boardEquiv (n m : ℕ) : Fin n × Fin m ≃ ((i : Fin 2) → Fin (![n, m] i)) :=
  (piFinTwoEquiv fun i => Fin (![n, m] i)).symm

-- The king's graph is the two-dimensional strong grid.
private def kingGraphIsoStrongGrid (n m : ℕ) : kingGraph n m ≃g strongGrid ![n, m] where
  toEquiv := boardEquiv n m
  map_rel_iff' := by
    intro p q
    rw [strongGrid_two_adj_iff, kingGraph_adj_iff, Fin.forall_fin_two,
      (boardEquiv n m).injective.ne_iff]
    simp only [and_assoc]
    exact Iff.rfl

/-- **First player wins Peaceable Kings.** For all natural numbers $n \ge 1$ and $m \ge 1$, the
first player wins Snort on the king's graph of the $n \times m$ board (the Peaceable Kings game).

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Theorem 8. -/
public theorem snortFirstPlayerWins_kingGraph (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    SnortFirstPlayerWins (kingGraph n m) :=
  snortFirstPlayerWins_of_isAlmostOpposable _
    (isAlmostOpposable_of_iso (kingGraphIsoStrongGrid n m)
      (isAlmostOpposable_strongGrid one_le_two ![n, m] (Fin.forall_fin_two.2 ⟨hn, hm⟩)))

end MetaMathlibExt
