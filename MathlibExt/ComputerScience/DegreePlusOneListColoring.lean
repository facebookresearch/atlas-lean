/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Degree-plus-one list coloring

This module defines `residualPalette`, which deletes the colors of a vertex's colored neighbors
from its palette, and proves `degreePlusOneListColoring_specification`: every instance of the
`(deg + 1)`-list-coloring problem has a proper list coloring, found by the greedy algorithm in
any vertex order; palettes truncate to exactly degree plus one with few colors in total;
uniform palettes satisfy the size condition under a degree bound; and deleting colored vertices
preserves the problem on the remaining graph.

Sources: Halldórsson, Kuhn, Nolin and Tonoyan, "Near-Optimal Distributed Degree+1 Coloring",
STOC 2022, https://arxiv.org/abs/2112.00604; Alon and Assadi, "Palette Sparsification Beyond
(Delta+1) Vertex Coloring", APPROX/RANDOM 2020, https://arxiv.org/abs/2006.10456; Ghaffari and
Kuhn, "Deterministic Distributed Vertex Coloring: Simpler, Faster, and without Network
Decomposition", FOCS 2021, https://arxiv.org/abs/2011.04511.
-/

@[expose] public section

namespace MetaMathlibExt.ComputerScience.DegreePlusOneListColoringWanted

/-- Delete from a vertex's palette the colors assigned to its colored neighbors. -/
def residualPalette {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin n → Finset ℕ) (colored : Finset (Fin n)) (χ : Fin n → ℕ)
    (v : Fin n) : Finset ℕ :=
  S v \ ((G.neighborFinset v ∩ colored).image χ)

/-- A vertex other than the rank-`k` vertex whose rank is below `k + 1` is below `k`. -/
private theorem val_lt_of_ne_of_lt_succ {n : ℕ} (order : Equiv.Perm (Fin n)) (k : ℕ)
    {a v : Fin n} (ha : (order.symm a).val = k) (hv : (order.symm v).val < k + 1)
    (hne : v ≠ a) : (order.symm v).val < k := by
  have hval : (order.symm v).val ≠ k := by
    intro he
    apply hne
    apply order.symm.injective
    have hxy : (order.symm v).val = (order.symm a).val := by omega
    exact Fin.ext hxy
  omega

/-- Without a rank-`k` vertex, rank below `k + 1` means rank below `k`. -/
private theorem val_lt_of_not_exists {n : ℕ} (order : Equiv.Perm (Fin n)) (k : ℕ)
    {v : Fin n} (h : ¬∃ a, (order.symm a).val = k)
    (hv : (order.symm v).val < k + 1) : (order.symm v).val < k := by
  have hne : (order.symm v).val ≠ k := fun he => h ⟨v, he⟩
  omega

/-- Greedy coloring of the vertices of rank below `k`: palette membership, properness, the
bound on earlier-neighbor colors and minimality of each color, by induction on `k`. -/
private theorem greedy_coloring_aux (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin n → Finset ℕ) (hS : ∀ v, G.degree v + 1 ≤ (S v).card)
    (order : Equiv.Perm (Fin n)) (k : ℕ) :
    ∃ χ : Fin n → ℕ,
      (∀ v, (order.symm v).val < k → χ v ∈ S v) ∧
      (∀ u v, (order.symm u).val < k → (order.symm v).val < k →
        G.Adj u v → χ u ≠ χ v) ∧
      (∀ v, (order.symm v).val < k →
        (((G.neighborFinset v).filter
          (fun u => order.symm u < order.symm v)).image χ).card ≤ G.degree v) ∧
      (∀ v d, (order.symm v).val < k → d ∈ S v →
        (∀ u, G.Adj u v → order.symm u < order.symm v → χ u ≠ d) → χ v ≤ d) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, fun v hv => absurd hv (Nat.not_lt_zero _),
      fun u v hu _ _ => absurd hu (Nat.not_lt_zero _),
      fun v hv => absurd hv (Nat.not_lt_zero _),
      fun v d hv _ _ => absurd hv (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨χ, hmem, hproper, hcard, hmin⟩ := ih
    by_cases h : ∃ a, (order.symm a).val = k
    · obtain ⟨a, ha⟩ := h
      set B : Finset ℕ := ((G.neighborFinset a).filter
        (fun u => order.symm u < order.symm a)).image χ with hBdef
      have hBcard : B.card ≤ G.degree a := by
        rw [hBdef]
        calc _ ≤ ((G.neighborFinset a).filter
                (fun u => order.symm u < order.symm a)).card := Finset.card_image_le
          _ ≤ (G.neighborFinset a).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = G.degree a := SimpleGraph.card_neighborFinset_eq_degree G a
      have hne : (S a \ B).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff]
        have h2 : (B ∩ S a).card ≤ G.degree a :=
          le_trans (Finset.card_le_card Finset.inter_subset_left) hBcard
        have h3 := hS a
        omega
      set c : ℕ := (S a \ B).min' hne with hcdef
      have hc_mem : c ∈ S a \ B := by
        rw [hcdef]
        exact Finset.min'_mem _ hne
      have hc_le : ∀ d ∈ S a \ B, c ≤ d := by
        intro d hd
        rw [hcdef]
        exact Finset.min'_le _ _ hd
      refine ⟨Function.update χ a c, ?_, ?_, ?_, ?_⟩
      · intro v hv
        by_cases huv : v = a
        · subst huv
          rw [Function.update_self]
          exact (Finset.mem_sdiff.mp hc_mem).1
        · rw [Function.update_of_ne huv c χ]
          exact hmem v (val_lt_of_ne_of_lt_succ order k ha hv huv)
      · intro u v hu hv hadj
        by_cases hua : u = a
        · by_cases hva : v = a
          · subst hua
            subst hva
            exact absurd hadj G.irrefl
          · have hua' := hua.symm
            subst hua'
            rw [Function.update_self, Function.update_of_ne hva c χ]
            intro hcon
            have hvB : χ v ∈ B := by
              rw [hBdef, Finset.mem_image]
              refine ⟨v, ?_, rfl⟩
              rw [Finset.mem_filter]
              refine ⟨?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]
                exact hadj
              · have h1 := val_lt_of_ne_of_lt_succ order k ha hv hva
                have h2 : (order.symm v).val < (order.symm a).val := by omega
                exact Fin.lt_def.mpr h2
            rw [← hcon] at hvB
            exact (Finset.mem_sdiff.mp hc_mem).2 hvB
        · by_cases hva : v = a
          · have hva' := hva.symm
            subst hva'
            rw [Function.update_of_ne hua c χ, Function.update_self]
            intro hcon
            have huB : χ u ∈ B := by
              rw [hBdef, Finset.mem_image]
              refine ⟨u, ?_, rfl⟩
              rw [Finset.mem_filter]
              refine ⟨?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]
                exact SimpleGraph.Adj.symm hadj
              · have h1 := val_lt_of_ne_of_lt_succ order k ha hu hua
                have h2 : (order.symm u).val < (order.symm a).val := by omega
                exact Fin.lt_def.mpr h2
            rw [hcon] at huB
            exact (Finset.mem_sdiff.mp hc_mem).2 huB
          · rw [Function.update_of_ne hua c χ, Function.update_of_ne hva c χ]
            exact hproper u v (val_lt_of_ne_of_lt_succ order k ha hu hua)
              (val_lt_of_ne_of_lt_succ order k ha hv hva) hadj
      · intro v hv
        have hagree : Set.EqOn (Function.update χ a c) χ
            ↑(((G.neighborFinset v).filter (fun u => order.symm u < order.symm v))) := by
          intro u hu
          rw [Finset.mem_coe, Finset.mem_filter] at hu
          apply Function.update_of_ne _ c χ
          intro hcon
          subst hcon
          have h2 := Fin.lt_def.mp hu.2
          omega
        rw [Finset.image_congr hagree]
        by_cases hva : v = a
        · subst hva
          exact hBcard
        · exact hcard v (val_lt_of_ne_of_lt_succ order k ha hv hva)
      · intro v d hv hdv havail
        by_cases hva : v = a
        · have hva' := hva.symm
          subst hva'
          rw [Function.update_self]
          apply hc_le
          rw [Finset.mem_sdiff]
          refine ⟨hdv, ?_⟩
          intro hdB
          rw [hBdef, Finset.mem_image] at hdB
          obtain ⟨u, hu, hud⟩ := hdB
          rw [Finset.mem_filter] at hu
          have huadj : G.Adj u a := by
            rw [SimpleGraph.mem_neighborFinset] at hu
            exact SimpleGraph.Adj.symm hu.1
          have hult : order.symm u < order.symm a := hu.2
          have hune : u ≠ a := by
            intro hcon
            subst hcon
            have h2 := Fin.lt_def.mp hult
            omega
          have h2 := havail u huadj hult
          rw [Function.update_of_ne hune c χ] at h2
          exact h2 hud
        · rw [Function.update_of_ne hva c χ]
          apply hmin v d (val_lt_of_ne_of_lt_succ order k ha hv hva) hdv
          intro u huadj hult
          have hune : u ≠ a := by
            intro hcon
            subst hcon
            have h2 := Fin.lt_def.mp hult
            have h3 := val_lt_of_ne_of_lt_succ order k ha hv hva
            omega
          simpa [Function.update_of_ne hune c χ] using havail u huadj hult
    · refine ⟨χ, fun v hv => hmem v (val_lt_of_not_exists order k h hv),
        fun u v hu hv hadj => hproper u v (val_lt_of_not_exists order k h hu)
          (val_lt_of_not_exists order k h hv) hadj,
        fun v hv => hcard v (val_lt_of_not_exists order k h hv),
        fun v d hv hdv havail =>
          hmin v d (val_lt_of_not_exists order k h hv) hdv havail⟩

/-- Every D1LC instance has a greedy proper list coloring in any vertex order. -/
private theorem exists_greedy_coloring (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Fin n → Finset ℕ)
    (hS : ∀ v, G.degree v + 1 ≤ (S v).card) (order : Equiv.Perm (Fin n)) :
    ∃ χ : G.Coloring ℕ,
      (∀ v, χ v ∈ S v) ∧
      (∀ v, (((G.neighborFinset v).filter
        (fun u => order.symm u < order.symm v)).image χ).card ≤ G.degree v) ∧
      ∀ v d, d ∈ S v →
        (∀ u, G.Adj u v → order.symm u < order.symm v → χ u ≠ d) → χ v ≤ d := by
  obtain ⟨χ, hmem, hproper, hcard, hmin⟩ := greedy_coloring_aux n G S hS order n
  refine ⟨⟨χ, fun {u v} huv =>
    hproper u v (order.symm u).isLt (order.symm v).isLt huv⟩,
    fun v => hmem v (order.symm v).isLt, fun v => hcard v (order.symm v).isLt,
    fun v d hdv havail => hmin v d (order.symm v).isLt hdv havail⟩

open scoped BigOperators in
/-- Palettes truncate to exactly degree plus one; the truncated palettes use few colors in
total, at most the square of the vertex count. -/
private theorem exists_truncation (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Fin n → Finset ℕ)
    (hS : ∀ v, G.degree v + 1 ≤ (S v).card) :
    ∃ T : Fin n → Finset ℕ,
      (∀ v, T v ⊆ S v ∧ (T v).card = G.degree v + 1) ∧
      (∀ χ : G.Coloring ℕ, (∀ v, χ v ∈ T v) → ∀ v, χ v ∈ S v) ∧
      (Finset.univ.biUnion T).card ≤ ∑ v, (G.degree v + 1) ∧
      (∑ v, (G.degree v + 1)) ≤ n ^ 2 ∧
      Nonempty ({c : ℕ // c ∈ Finset.univ.biUnion T} ↪ Fin (n ^ 2)) := by
  have h : ∀ v, ∃ t ⊆ S v, t.card = G.degree v + 1 :=
    fun v => Finset.exists_subset_card_eq (hS v)
  choose T hTsub hTcard using h
  have hcardsum : (Finset.univ.biUnion T).card ≤ ∑ v, (G.degree v + 1) :=
    calc (Finset.univ.biUnion T).card ≤ ∑ v ∈ Finset.univ, (T v).card :=
            Finset.card_biUnion_le
      _ = ∑ v, (G.degree v + 1) := Finset.sum_congr rfl (fun v _ => hTcard v)
  have hsum : (∑ v, (G.degree v + 1)) ≤ n ^ 2 := by
    calc ∑ v, (G.degree v + 1) ≤ ∑ _v : Fin n, n :=
            Finset.sum_le_sum (fun v _ => by
              have hlt := SimpleGraph.degree_lt_card_verts (G := G) v
              rw [Fintype.card_fin] at hlt
              omega)
        _ = n ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              pow_two]
  have hle : (Finset.univ.biUnion T).card ≤ n ^ 2 := le_trans hcardsum hsum
  have hembed : Nonempty ({c : ℕ // c ∈ Finset.univ.biUnion T} ↪ Fin (n ^ 2)) := by
    have := Finset.fintypeCoeSort (Finset.univ.biUnion T)
    have hcard : Fintype.card {c : ℕ // c ∈ Finset.univ.biUnion T} ≤ n ^ 2 :=
      calc Fintype.card {c : ℕ // c ∈ Finset.univ.biUnion T} =
              (Finset.univ.biUnion T).card := Fintype.card_coe _
        _ ≤ n ^ 2 := hle
    exact ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)⟩
  exact ⟨T, fun v => ⟨hTsub v, hTcard v⟩, fun χ hχ v => hTsub v (hχ v), hcardsum,
    hsum, hembed⟩

/-- Uniform palettes `1, …, Δ + 1` satisfy the size condition under a degree bound. -/
private theorem uniform_palette_bound (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (v : Fin n) :
    G.degree v + 1 ≤ (Finset.Icc 1 (Δ + 1)).card := by
  rw [Nat.card_Icc]
  have h2 := hΔ v
  omega

/-- Deleting colored vertices and their colors from neighboring palettes preserves the D1LC
size condition, and the residual palettes truncate to exact size. -/
private theorem residual_preserves (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Fin n → Finset ℕ)
    (hS : ∀ v, G.degree v + 1 ≤ (S v).card) (colored : Finset (Fin n))
    (χ : Fin n → ℕ) (v : {v : Fin n // v ∉ colored}) :
    (G.induce {v : Fin n | v ∉ colored}).degree v + 1 ≤
        (residualPalette G S colored χ v.val).card ∧
      ∃ T : Finset ℕ, T ⊆ residualPalette G S colored χ v.val ∧
        T.card = (G.induce {v : Fin n | v ∉ colored}).degree v + 1 := by
  have hle : (G.induce {v : Fin n | v ∉ colored}).degree v + 1 ≤
      (residualPalette G S colored χ v.val).card := by
    have hmap := SimpleGraph.map_neighborFinset_induce
      (s := {v : Fin n | v ∉ colored}) (G := G) v
    have hmapcard : ((G.induce {v : Fin n | v ∉ colored}).neighborFinset v).card =
        ((G.neighborFinset v.val) ∩ {v : Fin n | v ∉ colored}.toFinset).card := by
      have h2 := congrArg Finset.card hmap
      simpa using h2
    have hinter : ((G.neighborFinset v.val) ∩ {v : Fin n | v ∉ colored}.toFinset) =
        (G.neighborFinset v.val) \ colored := by
      ext x
      simp [Finset.mem_inter, Finset.mem_sdiff]
    have h1 : ((G.induce {v : Fin n | v ∉ colored}).neighborFinset v).card =
        ((G.neighborFinset v.val) \ colored).card :=
      hmapcard.trans (congrArg _ hinter)
    have hdeg : (G.induce {v : Fin n | v ∉ colored}).degree v =
        ((G.neighborFinset v.val) \ colored).card :=
      calc (G.induce {v : Fin n | v ∉ colored}).degree v =
              ((G.induce {v : Fin n | v ∉ colored}).neighborFinset v).card :=
              (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
        _ = ((G.neighborFinset v.val) \ colored).card := h1
    have hpart : ((G.neighborFinset v.val) \ colored).card +
        ((G.neighborFinset v.val) ∩ colored).card = (G.neighborFinset v.val).card :=
      Finset.card_sdiff_add_card_inter _ _
    have himg : (((G.neighborFinset v.val) ∩ colored).image χ).card ≤
        ((G.neighborFinset v.val) ∩ colored).card := Finset.card_image_le
    have hdegG : G.degree v.val = (G.neighborFinset v.val).card :=
      (SimpleGraph.card_neighborFinset_eq_degree G v.val).symm
    have hS' := hS v.val
    unfold residualPalette
    rw [Finset.card_sdiff]
    have hinter2 : ((((G.neighborFinset v.val) ∩ colored).image χ) ∩ S v.val).card ≤
        ((G.neighborFinset v.val) ∩ colored).card :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) himg
    omega
  exact ⟨hle, Finset.exists_subset_card_eq hle⟩

open scoped BigOperators in
/-- **Degree-plus-one list coloring (D1LC).** For a finite simple graph, every palette has at
least one more distinct color than its vertex's degree. Every such instance has a proper list
coloring; greedily taking the least unblocked color works in any vertex order.

Palettes can be truncated to exactly degree plus one, and every coloring from the truncated
palettes solves the original instance. Their union has at most the sum of these sizes, which is
at most the square of the vertex count; its colors can be injectively renamed to `1, …, n²`
(the displayed embedding uses `Fin (n²)`, with a label read as its value plus one).
Uniform palettes `1, …, Δ + 1` satisfy the condition when every degree is at most `Δ`.
Deleting colored vertices and their colors from neighboring palettes preserves D1LC, and the
residual palettes can again be truncated to exact size. No connectivity assumption is imposed;
vertex numbering and the permutation describing the processing order are arbitrary. Natural
number colors represent arbitrary finite palettes after an injective renaming.

Sources: Halldórsson, Kuhn, Nolin and Tonoyan, "Near-Optimal Distributed Degree+1 Coloring",
STOC 2022, https://arxiv.org/abs/2112.00604; Alon and Assadi, "Palette Sparsification Beyond
(Delta+1) Vertex Coloring", APPROX/RANDOM 2020, https://arxiv.org/abs/2006.10456; Ghaffari and
Kuhn, "Deterministic Distributed Vertex Coloring: Simpler, Faster, and without Network
Decomposition", FOCS 2021, https://arxiv.org/abs/2011.04511. -/
public theorem degreePlusOneListColoring_specification
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin n → Finset ℕ) (hS : ∀ v, G.degree v + 1 ≤ (S v).card) :
    (∀ order : Equiv.Perm (Fin n), ∃ χ : G.Coloring ℕ,
      (∀ v, χ v ∈ S v) ∧
      (∀ v, (((G.neighborFinset v).filter
        (fun u => order.symm u < order.symm v)).image χ).card ≤ G.degree v) ∧
      ∀ v d, d ∈ S v →
        (∀ u, G.Adj u v → order.symm u < order.symm v → χ u ≠ d) → χ v ≤ d) ∧
    (∃ T : Fin n → Finset ℕ,
      (∀ v, T v ⊆ S v ∧ (T v).card = G.degree v + 1) ∧
      (∀ χ : G.Coloring ℕ, (∀ v, χ v ∈ T v) → ∀ v, χ v ∈ S v) ∧
      (Finset.univ.biUnion T).card ≤ ∑ v, (G.degree v + 1) ∧
      (∑ v, (G.degree v + 1)) ≤ n ^ 2 ∧
      Nonempty ({c : ℕ // c ∈ Finset.univ.biUnion T} ↪ Fin (n ^ 2))) ∧
    (∀ Δ : ℕ, (∀ v, G.degree v ≤ Δ) →
      ∀ v, G.degree v + 1 ≤ (Finset.Icc 1 (Δ + 1)).card) ∧
    (∀ (colored : Finset (Fin n)) (χ : Fin n → ℕ),
      ∀ v : {v : Fin n // v ∉ colored},
        (G.induce {v : Fin n | v ∉ colored}).degree v + 1 ≤
          (residualPalette G S colored χ v.val).card ∧
        ∃ T : Finset ℕ, T ⊆ residualPalette G S colored χ v.val ∧
          T.card = (G.induce {v : Fin n | v ∉ colored}).degree v + 1)
    := by
  refine ⟨fun order => exists_greedy_coloring n G S hS order,
    exists_truncation n G S hS, fun Δ hΔ v => uniform_palette_bound n G Δ hΔ v,
    fun colored χ v => residual_preserves n G S hS colored χ v⟩

end MetaMathlibExt.ComputerScience.DegreePlusOneListColoringWanted

namespace MathlibExt.ComputerScience.PaletteSparsificationWanted

/-- An assignment chooses a color from each list and separates adjacent vertices. -/
def IsListColoring (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)
    (χ : Fin n → ℕ) : Prop :=
  (∀ v, χ v ∈ L v) ∧ ∀ u v, G.Adj u v → χ u ≠ χ v

/-- The conflict graph retains exactly the edges whose endpoint lists intersect. -/
def conflictGraph (n : ℕ) (G : SimpleGraph (Fin n))
    (L : Fin n → Finset ℕ) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (L u ∩ L v).Nonempty
  symm := ⟨fun u v h => ⟨G.adj_symm h.1, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun u h => G.irrefl h.1⟩

/-- **List colorings are preserved by the conflict graph.**
For any finite lists on a simple graph, an assignment is a proper list coloring if and only
if it is a proper list coloring after deleting the edges with disjoint endpoint lists.

Source: Assadi, Chen and Khanna, [*Sublinear Algorithms for (Δ + 1) Vertex Coloring*, §4, proof of Lemma 4.1(1), p. 14](https://arxiv.org/pdf/1807.08886v2#page=16),
for lists sampled from the common palette. The assignment equivalence does not require a
probability assumption. -/
theorem isListColoring_conflict_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (L : Fin n → Finset ℕ) (χ : Fin n → ℕ) :
    IsListColoring n G L χ ↔ IsListColoring n (conflictGraph n G L) L χ := by
  refine ⟨fun h ↦ ⟨h.1, fun u v adj ↦ h.2 u v adj.1⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  intro u v adj eq
  have mem : χ u ∈ L v := eq ▸ h.1 v
  exact h.2 u v ⟨adj, χ u, Finset.mem_inter.mpr ⟨h.1 u, mem⟩⟩ eq

end MathlibExt.ComputerScience.PaletteSparsificationWanted
