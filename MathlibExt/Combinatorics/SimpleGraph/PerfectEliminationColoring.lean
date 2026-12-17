/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.WellFounded

/-!
# Greedy coloring along a perfect elimination order

Color the vertices of a simple graph in the reverse of a perfect elimination order, each with the
least natural number not used by its already colored neighbors. The already colored neighbors of
a vertex come after it in the order, so together with it they form a clique, and the color chosen
is less than the clique number $\omega(G)$. The coloring is proper and its colors are exactly
$0, \dots, \omega(G) - 1$, so the chromatic number of the graph equals its clique number.

## Main results

* `SimpleGraph.greedy_coloring_perfectEliminationOrder`: the theorem.

## Implementation notes

The greedy coloring is defined on positions by well-founded recursion on `>`, which is
well-founded on `Fin n`. The colors used are at least as many as the chromatic number, which is
at least the clique number (`SimpleGraph.cliqueNum_le_chromaticNumber`), and they are all less
than the clique number, so they are exactly the first $\omega(G)$ natural numbers.

## References

* [S. Hack, D. Grund and G. Goos, *Register allocation for programs in SSA-form*
  (Section 3, pp. 250–251)][hack2006register]
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {n : ℕ}

-- The greedy coloring along the reverse of the order `e`, on positions: position `i` gets the
-- least color not used at its later neighbors.
private noncomputable def greedyColorAt (G : SimpleGraph V) (e : Fin n ≃ V) : Fin n → ℕ :=
  (wellFounded_gt (α := Fin n)).fix fun i rec =>
    sInf {k | ∀ j (h : i < j), G.Adj (e i) (e j) → rec j h ≠ k}

private theorem greedyColorAt_eq (G : SimpleGraph V) (e : Fin n ≃ V) (i : Fin n) :
    greedyColorAt G e i =
      sInf {k | ∀ j, i < j → G.Adj (e i) (e j) → greedyColorAt G e j ≠ k} := by
  rw [greedyColorAt, WellFounded.fix_eq]

-- Finitely many exclusions leave some color free.
private theorem exists_free_color (f : Fin n → ℕ) (p q : Fin n → Prop) :
    ∃ k : ℕ, ∀ j, p j → q j → f j ≠ k := by
  classical
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (Finset.univ.image f)
  exact ⟨k, fun j _ _ hj => hk (hj ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))⟩

/-- **Greedy coloring along a perfect elimination order.** Let $G$ be a simple graph whose
vertices are listed without repetition as $v_1, \dots, v_n$, and let this listing be a perfect
elimination order: for each $i$, the neighbors of $v_i$ among $v_i, \dots, v_n$ are pairwise
adjacent. Color $v_n, v_{n-1}, \dots, v_1$ in this order, each with the least natural number not
used by its already colored neighbors: $c(v_i)$ is the least $k$ such that $c(v_j) \ne k$ for
every neighbor $v_j$ of $v_i$ with $j > i$. Let $\omega(G)$ be the largest number of vertices of
a clique of $G$. Then

1. these equations determine a unique coloring $c$ of the vertices by natural numbers;
2. $c$ is proper, that is, adjacent vertices have different colors, and its colors are exactly
   $0, 1, \dots, \omega(G) - 1$, so it uses exactly $\omega(G)$ colors;
3. the chromatic number of $G$, the least number of colors of a proper coloring, is $\omega(G)$.

Here the listing is an equivalence $e$ from $\{0, \dots, n - 1\}$ to the vertices, with
$v_{i+1} = e(i)$.

Source: [S. Hack, D. Grund and G. Goos, *Register allocation for programs in SSA-form*
(Section 3, pp. 250–251)][hack2006register], where the coloring is described, its colors are
bounded by the size of the largest clique, and its optimality is credited to Golumbic's textbook;
the uniqueness and the exact set of colors are derived here. -/
theorem greedy_coloring_perfectEliminationOrder (G : SimpleGraph V) (e : Fin n ≃ V)
    (he : G.IsPerfectEliminationOrder e) :
    (∃! c : V → ℕ, ∀ i : Fin n,
        c (e i) = sInf {k | ∀ j, i < j → G.Adj (e i) (e j) → c (e j) ≠ k}) ∧
      (∀ c : V → ℕ, (∀ i : Fin n,
          c (e i) = sInf {k | ∀ j, i < j → G.Adj (e i) (e j) → c (e j) ≠ k}) →
        (∀ u v, G.Adj u v → c u ≠ c v) ∧ Set.range c = Set.Iio G.cliqueNum) ∧
      G.chromaticNumber = G.cliqueNum := by
  classical
  have : Finite V := Finite.of_equiv _ e
  have hpeo := isPerfectEliminationOrder_iff.1 he
  -- Any coloring obeying the greedy equations is proper and uses colors below `cliqueNum`.
  have hprop : ∀ c : V → ℕ, (∀ i : Fin n,
      c (e i) = sInf {k | ∀ j, i < j → G.Adj (e i) (e j) → c (e j) ≠ k}) →
      (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ v, c v < G.cliqueNum := by
    intro c hc
    -- The color of `e i` avoids the colors of its later neighbors.
    have hmem (i : Fin n) : ∀ j, i < j → G.Adj (e i) (e j) → c (e j) ≠ c (e i) := by
      have hne : ({k | ∀ j, i < j → G.Adj (e i) (e j) → c (e j) ≠ k} : Set ℕ).Nonempty :=
        exists_free_color (fun j => c (e j)) (fun j => i < j) (fun j => G.Adj (e i) (e j))
      rw [hc i]
      exact Nat.sInf_mem hne
    refine ⟨fun u v huv => ?_, fun v => ?_⟩
    · have hne : e.symm u ≠ e.symm v := fun h => huv.ne (e.symm.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · have := hmem (e.symm u) (e.symm v) h (by simpa using huv)
        simpa using this.symm
      · have := hmem (e.symm v) (e.symm u) h (by simpa using huv.symm)
        simpa using this
    · -- The later neighbors of `v`, with `v`, form a clique.
      set i := e.symm v with hi
      let T : Finset (Fin n) := Finset.univ.filter fun j => i < j ∧ G.Adj (e i) (e j)
      let X : Finset ℕ := T.image fun j => c (e j)
      have hclique : G.IsClique ((insert (e i) (T.map e.toEmbedding) : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe, Equiv.coe_toEmbedding, T, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx hy
        rcases hx with rfl | ⟨j, ⟨hj, hjadj⟩, rfl⟩ <;> rcases hy with rfl | ⟨k, ⟨hk, hkadj⟩, rfl⟩
        · exact absurd rfl hxy
        · exact hkadj
        · exact hjadj.symm
        · exact hpeo hj hk (fun h => hxy (congrArg e h)) hjadj hkadj
      have hnot : e i ∉ T.map e.toEmbedding := by
        intro h
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 h
        exact (ne_of_lt (Finset.mem_filter.1 hj).2.1).symm (e.injective hji)
      have hcard : T.card + 1 ≤ G.cliqueNum := by
        have h := hclique.card_le_cliqueNum
        rwa [Finset.card_insert_of_notMem hnot, Finset.card_map] at h
      -- Some color at most `X.card` is free, so the chosen color is at most `X.card`.
      obtain ⟨k, hkr, hkX⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := X) (t := Finset.range (X.card + 1)) (by simp)
      have hk : k ∈ {k | ∀ j, i < j → G.Adj (e i) (e j) → c (e j) ≠ k} := by
        intro j hj hjadj hjk
        exact hkX (hjk ▸ Finset.mem_image_of_mem _ (by simp [T, hj, hjadj]))
      have hle : c (e i) ≤ X.card := by
        rw [hc i]
        exact (Nat.sInf_le hk).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hkr))
      have hXT : X.card ≤ T.card := Finset.card_image_le
      have : c v = c (e i) := by rw [hi, Equiv.apply_symm_apply]
      omega
  -- The greedy coloring exists and is unique.
  let c₀ : V → ℕ := fun v => greedyColorAt G e (e.symm v)
  have hc₀ : ∀ i : Fin n,
      c₀ (e i) = sInf {k | ∀ j, i < j → G.Adj (e i) (e j) → c₀ (e j) ≠ k} := by
    intro i
    simp only [c₀, Equiv.symm_apply_apply]
    exact greedyColorAt_eq G e i
  have huniq : ∀ c : V → ℕ, (∀ i : Fin n,
      c (e i) = sInf {k | ∀ j, i < j → G.Adj (e i) (e j) → c (e j) ≠ k}) → c = c₀ := by
    intro c hc
    have h : ∀ i, c (e i) = c₀ (e i) := by
      intro i
      induction i using (wellFounded_gt (α := Fin n)).induction with
      | _ i ih =>
        rw [hc i, hc₀ i]
        congr 1
        ext k
        simp only [Set.mem_ofPred_eq]
        exact forall_congr' fun j => forall_congr' fun hj => by rw [ih j hj]
    funext v
    simpa using h (e.symm v)
  -- A proper coloring with colors below `cliqueNum` bounds the chromatic number.
  have hχ : G.chromaticNumber = G.cliqueNum := by
    obtain ⟨hp, hlt⟩ := hprop c₀ hc₀
    refine le_antisymm ?_ G.cliqueNum_le_chromaticNumber
    have hcol : G.Colorable G.cliqueNum :=
      ⟨Coloring.mk (fun v => ⟨c₀ v, hlt v⟩) fun {u v} huv h => hp u v huv (congrArg Fin.val h)⟩
    exact hcol.chromaticNumber_le
  refine ⟨⟨c₀, hc₀, huniq⟩, fun c hc => ?_, hχ⟩
  obtain ⟨hp, hlt⟩ := hprop c hc
  refine ⟨hp, ?_⟩
  -- The colors used: all below `cliqueNum`, and at least `cliqueNum` of them.
  let R : Finset ℕ := Finset.univ.image fun j : Fin n => c (e j)
  have hR : Set.range c = (R : Set ℕ) := by
    ext k
    simp only [Set.mem_range, Finset.coe_image, Finset.coe_univ, Set.image_univ, R]
    exact ⟨fun ⟨v, hv⟩ => ⟨e.symm v, by simpa using hv⟩, fun ⟨j, hj⟩ => ⟨e j, hj⟩⟩
  have hsub : R ⊆ Finset.range G.cliqueNum := by
    intro k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (hlt _)
  have hcard : G.cliqueNum ≤ R.card := by
    let C : G.Coloring R := Coloring.mk
      (fun v => ⟨c v, Finset.mem_image.2 ⟨e.symm v, Finset.mem_univ _, by simp⟩⟩)
      fun {u v} huv h => hp u v huv (congrArg Subtype.val h)
    have h := G.cliqueNum_le_chromaticNumber.trans C.colorable.chromaticNumber_le
    simpa using h
  have hR' : R = Finset.range G.cliqueNum :=
    Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)
  rw [hR, hR', Finset.coe_range]

end SimpleGraph
