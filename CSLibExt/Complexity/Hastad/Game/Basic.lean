/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Game
import Mathlib.Data.List.Basic

/-!
# Shape of products, powers and padding of projection games

Basic facts about the indexed projection games of `CSLibExt.Complexity.Hastad.Game`:

* the vertex counts and alphabet sizes of `IGame.prod`, `IGame.pow` and `IGame.padGame`
  (`(G.pow k).nU = G.nU ^ k`, `(G.pow k).LA = G.LA ^ k`, …);
* edge counts: `|(G.prod H).edges| = |G.edges| · |H.edges|` and `|(G.pow k).edges| = |G.edges| ^ k`;
* well-formedness and satisfiability are preserved by products and powers, and hold for the
  trivial and the padding games;
* padding: the product with a padding game has the same value bound, and a padded power of a
  well-formed game with at least one edge and nonempty alphabets is well formed, has an edge, a
  nonempty right alphabet and a left alphabet of size at least the padding.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, §3 (the two-prover protocol and its `u`-fold parallel repetition).
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

namespace IGame

/-! ### Sizes -/

/-- **Left vertices of a product.** `(G.prod H).nU = G.nU · H.nU`. -/
@[simp] theorem prod_nU (G H : IGame) : (G.prod H).nU = G.nU * H.nU := rfl

/-- **Right vertices of a product.** `(G.prod H).nV = G.nV · H.nV`. -/
@[simp] theorem prod_nV (G H : IGame) : (G.prod H).nV = G.nV * H.nV := rfl

/-- **Left labels of a product.** `(G.prod H).LA = G.LA · H.LA`. -/
@[simp] theorem prod_LA (G H : IGame) : (G.prod H).LA = G.LA * H.LA := rfl

/-- **Right labels of a product.** `(G.prod H).LB = G.LB · H.LB`. -/
@[simp] theorem prod_LB (G H : IGame) : (G.prod H).LB = G.LB * H.LB := rfl

/-- **Left vertices of a power.** `(G.pow k).nU = G.nU ^ k`. -/
theorem pow_nU (G : IGame) (k : ℕ) : (G.pow k).nU = G.nU ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow, prod, ih, pow_succ']

/-- **Right vertices of a power.** `(G.pow k).nV = G.nV ^ k`. -/
theorem pow_nV (G : IGame) (k : ℕ) : (G.pow k).nV = G.nV ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow, prod, ih, pow_succ']

/-- **Left labels of a power.** `(G.pow k).LA = G.LA ^ k`. -/
theorem pow_LA (G : IGame) (k : ℕ) : (G.pow k).LA = G.LA ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow, prod, ih, pow_succ']

/-- **Right labels of a power.** `(G.pow k).LB = G.LB ^ k`. -/
theorem pow_LB (G : IGame) (k : ℕ) : (G.pow k).LB = G.LB ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow, prod, ih, pow_succ']

/-- **Shape of the padding game.** `padGame M` has one left vertex, one right vertex, `M` left
labels and one right label. -/
theorem padGame_shape (M : ℕ) :
    (padGame M).nU = 1 ∧ (padGame M).nV = 1 ∧ (padGame M).LA = M ∧ (padGame M).LB = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Edges -/

/-- **Edges of a product.** The edges of `G.prod H` are the combinations
`(u' + H.nU · u, v' + H.nV · v, prodProj π π')` of an edge `(u, v, π)` of `G` and an edge
`(u', v', π')` of `H`. -/
theorem mem_prod_edges {G H : IGame}
    {x : ℕ × ℕ × (Fin (G.LA * H.LA) → Fin (G.LB * H.LB))} :
    x ∈ (G.prod H).edges ↔ ∃ e ∈ G.edges, ∃ f ∈ H.edges,
      x = (f.1 + H.nU * e.1, f.2.1 + H.nV * e.2.1, prodProj e.2.2 f.2.2) := by
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact ⟨e, he, f, hf, rfl⟩
  · rintro ⟨e, he, f, hf, rfl⟩
    exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨f, hf, rfl⟩⟩

/-- **Edge count of a product game.** `|(G.prod H).edges| = |G.edges| · |H.edges|`. -/
theorem prod_edges_length (G H : IGame) :
    (G.prod H).edges.length = G.edges.length * H.edges.length := by
  simp [prod, List.length_flatMap]

/-- **Edge count of a power game.** `|(G.pow k).edges| = |G.edges| ^ k`. -/
theorem pow_edges_length (G : IGame) (k : ℕ) : (G.pow k).edges.length = G.edges.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (G.prod (G.pow k)).edges.length = _
    rw [prod_edges_length, ih, pow_succ']

/-! ### Well-formedness -/

/-- **The trivial game is well formed.** Its only edge `(0, 0, id)` has `0 < 1` on both sides. -/
theorem unit_wellFormed : unit.WellFormed := by
  intro e he
  cases he with
  | head => exact ⟨Nat.one_pos, Nat.one_pos⟩
  | tail _ h => cases h

/-- **The padding game is well formed.** Its only edge `(0, 0, π)` has `0 < 1` on both sides. -/
theorem padGame_wellFormed (M : ℕ) : (padGame M).WellFormed := by
  intro e he
  cases he with
  | head => exact ⟨Nat.one_pos, Nat.one_pos⟩
  | tail _ h => cases h

/-- **Products of well-formed games are well formed.** If `u < G.nU`, `v < G.nV`, `u' < H.nU`
and `v' < H.nV` then `u' + H.nU u < G.nU H.nU` and `v' + H.nV v < G.nV H.nV`. -/
theorem prod_wellFormed (G H : IGame) (hG : G.WellFormed) (hH : H.WellFormed) :
    (G.prod H).WellFormed := by
  intro x hx
  obtain ⟨e, he, f, hf, rfl⟩ := mem_prod_edges.mp hx
  obtain ⟨he1, he2⟩ := hG e he
  obtain ⟨hf1, hf2⟩ := hH f hf
  change f.1 + H.nU * e.1 < G.nU * H.nU ∧ f.2.1 + H.nV * e.2.1 < G.nV * H.nV
  have hu : H.nU * (e.1 + 1) ≤ H.nU * G.nU := Nat.mul_le_mul_left _ he1
  have hv : H.nV * (e.2.1 + 1) ≤ H.nV * G.nV := Nat.mul_le_mul_left _ he2
  rw [Nat.mul_succ] at hu hv
  rw [Nat.mul_comm G.nU, Nat.mul_comm G.nV]
  omega

/-- **Powers of well-formed games are well formed.** `G.pow k` is well formed for every `k`. -/
theorem pow_wellFormed (G : IGame) (hG : G.WellFormed) (k : ℕ) : (G.pow k).WellFormed := by
  induction k with
  | zero => exact unit_wellFormed
  | succ k ih => exact prod_wellFormed _ _ hG ih

/-! ### Satisfiability -/

/-- **The trivial game is satisfiable.** -/
theorem unit_satisfiable : unit.Satisfiable := by
  refine ⟨fun _ => (0 : Fin 1), fun _ => (0 : Fin 1), ?_⟩
  intro e he
  cases he with
  | head => rfl
  | tail _ h => cases h

/-- **The padding game is satisfiable when `M > 0`.** Any labeling makes its constant projection
pass. -/
theorem padGame_satisfiable (M : ℕ) (hM : 0 < M) : (padGame M).Satisfiable := by
  refine ⟨fun _ => (⟨0, hM⟩ : Fin M), fun _ => (0 : Fin 1), ?_⟩
  intro e he
  cases he with
  | head => rfl
  | tail _ h => cases h

/-- **Products of satisfiable games are satisfiable.** If `G` is satisfied by `(σ, τ)` and the
well-formed game `H` by `(σ', τ')`, then `G.prod H` is satisfied by labeling the left vertex
`n` with the pair `(σ (n / H.nU), σ' (n % H.nU))` and the right vertex `n` with
`(τ (n / H.nV), τ' (n % H.nV))`. -/
theorem prod_satisfiable (G H : IGame) (hH : H.WellFormed)
    (hGs : G.Satisfiable) (hHs : H.Satisfiable) : (G.prod H).Satisfiable := by
  obtain ⟨σ, τ, hστ⟩ := hGs
  obtain ⟨σ', τ', hστ'⟩ := hHs
  refine ⟨fun n => finProdFinEquiv (σ (n / H.nU), σ' (n % H.nU)),
    fun n => finProdFinEquiv (τ (n / H.nV), τ' (n % H.nV)), ?_⟩
  intro x hx
  obtain ⟨e, he, f, hf, rfl⟩ := mem_prod_edges.mp hx
  obtain ⟨hf1, hf2⟩ := hH f hf
  have h1 := hστ e he
  have h2 := hστ' f hf
  simp only [passes, decide_eq_true_eq] at h1 h2 ⊢
  have hu : (f.1 + H.nU * e.1) / H.nU = e.1 := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hf1, zero_add]
  have hu' : (f.1 + H.nU * e.1) % H.nU = f.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf1]
  have hv : (f.2.1 + H.nV * e.2.1) / H.nV = e.2.1 := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hf2, zero_add]
  have hv' : (f.2.1 + H.nV * e.2.1) % H.nV = f.2.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf2]
  simp only [hu, hu', hv, hv', prodProj, Equiv.symm_apply_apply, h1, h2]
  rfl

/-- **Powers of satisfiable games are satisfiable.** If `G` is well formed and satisfiable, so
is `G.pow k` for every `k`. -/
theorem pow_satisfiable (G : IGame) (hG : G.WellFormed) (hGs : G.Satisfiable) (k : ℕ) :
    (G.pow k).Satisfiable := by
  induction k with
  | zero => exact unit_satisfiable
  | succ k ih => exact prod_satisfiable _ _ (pow_wellFormed G hG k) hGs ih

/-! ### Padding -/

/-- **Padding does not increase the value.** If `G` has value at most `η`, so does its product
with a padding game. -/
theorem prod_padGame_valueAtMost (G : IGame) (M : ℕ) (η : ℝ) (hG : G.ValueAtMost η) :
    (G.prod (padGame M)).ValueAtMost η := by
  intro σ τ
  have hedges : (G.prod (padGame M)).edges = G.edges.map fun e =>
      ((e.1, e.2.1, prodProj e.2.2 (fun _ : Fin M => (0 : Fin 1))) :
        ℕ × ℕ × (Fin (G.prod (padGame M)).LA → Fin (G.prod (padGame M)).LB)) := by
    simp only [prod, padGame, List.map_cons, List.map_nil, zero_add, one_mul]
    exact List.map_eq_flatMap.symm
  let σ0 : ℕ → Fin G.LA := fun n => (finProdFinEquiv.symm (σ n)).1
  let τ0 : ℕ → Fin G.LB := fun n => (finProdFinEquiv.symm (τ n)).1
  have hle : (G.prod (padGame M)).passCount σ τ ≤ G.passCount σ0 τ0 := by
    unfold passCount
    rw [hedges, List.filter_map, List.length_map]
    apply (List.monotone_filter_right _ _).length_le
    intro e he
    simp only [Function.comp_apply, passes, decide_eq_true_eq] at he ⊢
    have := congrArg (fun z => (finProdFinEquiv.symm z).1) he
    simpa [prodProj, σ0, τ0] using this
  have hlen : (G.prod (padGame M)).edges.length = G.edges.length := by
    rw [hedges, List.length_map]
  calc ((G.prod (padGame M)).passCount σ τ : ℝ) ≤ G.passCount σ0 τ0 := by exact_mod_cast hle
    _ ≤ η * G.edges.length := hG σ0 τ0
    _ = η * (G.prod (padGame M)).edges.length := by rw [hlen]

/-- **Shape of a padded power game.** If `H` is well formed with at least one edge and nonempty
alphabets, then `(H.pow k).prod (padGame M)` is well formed, has at least one edge, has a nonempty
right alphabet and has left alphabet of size at least `M`. -/
theorem padded_pow_facts (H : IGame) (hH : H.WellFormed) (hpos : 0 < H.edges.length)
    (hLA : 0 < H.LA) (hLB : 0 < H.LB) (k M : ℕ) :
    ((H.pow k).prod (padGame M)).WellFormed ∧ 0 < ((H.pow k).prod (padGame M)).edges.length ∧
      0 < ((H.pow k).prod (padGame M)).LB ∧ M ≤ ((H.pow k).prod (padGame M)).LA := by
  refine ⟨prod_wellFormed _ _ (pow_wellFormed H hH k) (padGame_wellFormed M), ?_, ?_, ?_⟩
  · rw [prod_edges_length, pow_edges_length]
    exact Nat.mul_pos (Nat.pow_pos (n := k) hpos) Nat.one_pos
  · change 0 < (H.pow k).LB * 1
    rw [pow_LB]
    exact Nat.mul_pos (Nat.pow_pos (n := k) hLB) Nat.one_pos
  · change M ≤ (H.pow k).LA * M
    rw [pow_LA]
    exact Nat.le_mul_of_pos_left M (Nat.pow_pos (n := k) hLA)

end IGame

end Cslib.Complexity.Hastad
