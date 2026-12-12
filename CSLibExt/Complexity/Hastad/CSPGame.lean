/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Pipeline
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# The constraint–variable game and products of projection games

The constraint–variable game of a binary constraint system is satisfiable when the system is, and
has value at most `1 - δ / 2` when every assignment violates a `δ` fraction of the constraints.
Products and powers of games preserve well-formedness and satisfiability, and padding the left
alphabet does not increase the value.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press 2009, §22.4 (Label Cover from a constraint system); J. Håstad, "Some optimal
inapproximability results", Journal of the ACM 48 (2001), 798-859, §2.4.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open Cslib.Complexity.PCPTheorem

/-- If every `f a` with `a ∈ l` has length `c`, then `|l.flatMap f| = c |l|`. -/
private theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hf a List.mem_cons_self,
      ih (fun b hb => hf b (List.mem_cons_of_mem a hb)), List.length_cons]
    ring

/-- The Boolean test in `fixEdge` holds iff `pred a b = true` for some `a, b`. -/
private theorem any_any_iff (pred : Fin 16 → Fin 16 → Bool) :
    (List.finRange 16).any (fun a => (List.finRange 16).any (fun b => pred a b)) = true ↔
      ∃ a b, pred a b = true := by
  simp [List.any_eq_true, List.mem_finRange]

/-- `firstSat pred` satisfies `pred` whenever some pair does. -/
private theorem firstSat_spec (pred : Fin 16 → Fin 16 → Bool) (h : ∃ a b, pred a b = true) :
    pred (firstSat pred).1 (firstSat pred).2 = true := by
  obtain ⟨a, b, hab⟩ := h
  unfold firstSat
  have hsome : (((List.finRange 16).flatMap fun a => (List.finRange 16).map fun b => (a, b)).find?
      (fun ab => pred ab.1 ab.2)).isSome = true :=
    List.find?_isSome.mpr ⟨(a, b), by simp [List.mem_flatMap, List.mem_finRange], hab⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  rw [hx, Option.getD_some]
  have hp := List.find?_some hx
  exact hp

/-- Every normalized label satisfies `pred` whenever some pair does. -/
private theorem normLabel_spec (pred : Fin 16 → Fin 16 → Bool) (h : ∃ a b, pred a b = true)
    (l : Fin (16 * 16)) : pred (normLabel pred l).1 (normLabel pred l).2 = true := by
  unfold normLabel
  split_ifs with hl
  · exact hl
  · exact firstSat_spec pred h

/-- If both game edges of the constraint `e` pass under the left label `l` and the right
labeling `τ`, then `τ` satisfies `e`. -/
private theorem fixEdge_sound (e : Edge16) (l : Fin (16 * 16)) (τ : ℕ → Fin 16)
    (h1 : (normLabel (fixEdge e).pred l).1 = τ (fixEdge e).u)
    (h2 : (normLabel (fixEdge e).pred l).2 = τ (fixEdge e).v) : e.sat τ = true := by
  unfold fixEdge at h1 h2
  split_ifs at h1 h2 with h
  · have := normLabel_spec e.pred ((any_any_iff _).mp h) l
    rw [h1, h2] at this
    exact this
  · have := normLabel_spec (fun a b => decide (a ≠ b)) ⟨0, 1, by decide⟩ l
    dsimp only at h1 h2
    simp only [h1, h2, ne_eq, decide_eq_true_eq, not_true_eq_false] at this

/-- **The constraint–variable game is well formed.** If every constraint `(u, v, pred)` of `C`
has `u, v < C.numVars`, every edge `(i, w, π)` of `cspGame C` has `i < |C.edges|` and
`w < C.numVars`. -/
theorem cspGame_wellFormed (C : RawCSP16) (hC : C.WellFormed) : (cspGame C).WellFormed := by
  intro x hx
  obtain ⟨⟨c, i⟩, hci, hx⟩ := List.mem_flatMap.mp hx
  have h1 := List.mem_zipIdx_iff_getElem?.mp hci
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp h1
  have hc := hC c (List.mem_of_getElem? h1)
  have hfix : (fixEdge c).u < C.numVars ∧ (fixEdge c).v < C.numVars := by
    unfold fixEdge
    split_ifs
    · exact hc
    · exact ⟨hc.1, hc.1⟩
  cases hx with
  | head => exact ⟨hi, hfix.1⟩
  | tail _ hx =>
    cases hx with
    | head => exact ⟨hi, hfix.2⟩
    | tail _ hx => cases hx

/-- **Edge count of the constraint–variable game.** It has two edges per constraint:
`|(cspGame C).edges| = 2 |C.edges|`. -/
theorem cspGame_edges_length (C : RawCSP16) :
    (cspGame C).edges.length = 2 * C.edges.length := by
  simp only [cspGame]
  rw [length_flatMap_const _ _ 2 (fun _ _ => rfl), List.length_zipIdx]

/-- **Completeness of the constraint–variable game.** A satisfiable system gives a satisfiable
game: if `σ` satisfies every constraint, label constraint `(u, v, pred)` by `(σ u, σ v)` and
variable `w` by `σ w`. -/
theorem cspGame_satisfiable (C : RawCSP16) (hC : C.Satisfiable) : (cspGame C).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hC
  have hsat : ∀ e ∈ C.edges, e.sat σ = true := by
    intro e he
    by_contra h
    have hmem : e ∈ C.edges.filter (fun e => !e.sat σ) :=
      List.mem_filter.mpr ⟨he, by simpa using h⟩
    rw [List.length_eq_zero_iff.mp hσ] at hmem
    simp at hmem
  refine ⟨(fun i => match C.edges[i]? with
      | some e => finProdFinEquiv (σ e.u, σ e.v)
      | none => 0 : ℕ → Fin (16 * 16)), σ, ?_⟩
  intro x hx
  obtain ⟨⟨c, i⟩, hci, hx⟩ := List.mem_flatMap.mp hx
  have h1 : C.edges[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hci
  have hc := hsat c (List.mem_of_getElem? h1)
  have hfix : fixEdge c = c := by
    unfold fixEdge
    simp only [(any_any_iff _).mpr ⟨_, _, hc⟩, ite_true]
  have hnorm : normLabel c.pred (finProdFinEquiv (σ c.u, σ c.v)) = (σ c.u, σ c.v) := by
    unfold normLabel
    simp only [Equiv.symm_apply_apply]
    simp only [Edge16.sat] at hc
    simp only [hc, ite_true]
  cases hx with
  | head =>
    simp only [IGame.passes, h1, hfix, hnorm, decide_eq_true_eq]
    rfl
  | tail _ hx =>
    cases hx with
    | head =>
    simp only [IGame.passes, h1, hfix, hnorm, decide_eq_true_eq]
    rfl
    | tail _ hx => cases hx

/-- The two game edges of one constraint: the passing ones plus `1` if `τ` violates the
constraint number at most `2`. -/
private theorem pair_bound (c : Edge16) (i : ℕ) (σ : ℕ → Fin (16 * 16)) (τ : ℕ → Fin 16) :
    (([(i, (fixEdge c).u, fun l => (normLabel (fixEdge c).pred l).1),
      (i, (fixEdge c).v, fun l => (normLabel (fixEdge c).pred l).2)] :
        List (ℕ × ℕ × (Fin (16 * 16) → Fin 16))).filter
      (fun e => decide (e.2.2 (σ e.1) = τ e.2.1))).length +
      (if c.sat τ then 0 else 1) ≤ 2 := by
  by_cases hs : c.sat τ = true
  · simp only [hs, ite_true, add_zero]
    exact (List.length_filter_le _ _).trans (by simp)
  · simp only [hs, Bool.false_eq_true, ite_false]
    simp only [List.filter_cons, List.filter_nil]
    split_ifs with ha hb hb <;> simp only [List.length_cons, List.length_nil]
    · exact absurd (fixEdge_sound c (σ i) τ (of_decide_eq_true ha) (of_decide_eq_true hb)) hs
    all_goals omega

/-- Summed over constraints: passing game edges plus violated constraints number at most
`2 |L|`. -/
private theorem cspGame_count (L : List Edge16) (n : ℕ) (σ : ℕ → Fin (16 * 16))
    (τ : ℕ → Fin 16) :
    (((L.zipIdx n).flatMap fun ei =>
      ([(ei.2, (fixEdge ei.1).u, fun l => (normLabel (fixEdge ei.1).pred l).1),
       (ei.2, (fixEdge ei.1).v, fun l => (normLabel (fixEdge ei.1).pred l).2)] :
        List (ℕ × ℕ × (Fin (16 * 16) → Fin 16)))).filter
      (fun e => decide (e.2.2 (σ e.1) = τ e.2.1))).length +
      (L.filter fun e => !e.sat τ).length ≤ 2 * L.length := by
  induction L generalizing n with
  | nil => simp
  | cons c L ih =>
    have hb := pair_bound c n σ τ
    have hi := ih (n + 1)
    have hL : ((c :: L).filter fun e => !e.sat τ).length =
        (L.filter fun e => !e.sat τ).length + if c.sat τ then 0 else 1 := by
      by_cases hs : c.sat τ = true <;> simp [hs]
    rw [List.zipIdx_cons, List.flatMap_cons, List.filter_append, List.length_append, hL,
      List.length_cons]
    dsimp only at hb ⊢
    omega

/-- **Soundness of the constraint–variable game.** If every assignment violates at least a `δ`
fraction of the constraints, every labeling makes at most a `1 - δ / 2` fraction of the game's
edges pass. -/
theorem cspGame_valueAtMost (C : RawCSP16) (δ : ℚ) (hC : C.UnsatAtLeast δ) :
    (cspGame C).ValueAtMost (1 - (δ : ℝ) / 2) := by
  intro σ τ
  have hpc : (cspGame C).passCount σ τ + C.unsatCount τ ≤ 2 * C.edges.length :=
    cspGame_count C.edges 0 σ τ
  rw [cspGame_edges_length]
  have hδ := hC τ
  unfold RawCSP16.unsatFracOf at hδ
  by_cases hm : C.edges.isEmpty = true
  · have hnil : C.edges = [] := List.isEmpty_iff.mp hm
    rw [hnil] at hpc
    simp only [List.length_nil, mul_zero, Nat.le_zero, Nat.add_eq_zero_iff] at hpc
    simp [hpc.1, hnil]
  · simp only [hm, Bool.false_eq_true, ite_false] at hδ
    have hpos : (0 : ℚ) < C.edges.length := by
      have : C.edges ≠ [] := fun h => hm (List.isEmpty_iff.mpr h)
      exact_mod_cast List.length_pos_iff.mpr this
    have hq : δ * C.edges.length ≤ C.unsatCount τ := (le_div_iff₀ hpos).mp hδ
    have hR : (δ : ℝ) * C.edges.length ≤ C.unsatCount τ := by exact_mod_cast hq
    have hpcR : ((cspGame C).passCount σ τ : ℝ) + C.unsatCount τ ≤ 2 * C.edges.length := by
      exact_mod_cast hpc
    push_cast
    linarith

namespace IGame

/-- The edges of `G.prod H` are the combinations of an edge of `G` and an edge of `H`. -/
private theorem mem_prod_edges {G H : IGame}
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

/-- **Products of well-formed games are well formed.** If `u < G.nU`, `v < G.nV`, `u' < H.nU`
and `v' < H.nV` then `u' + H.nU u < G.nU H.nU` and `v' + H.nV v < G.nV H.nV`. -/
theorem prod_wellFormed (G H : IGame) (hG : G.WellFormed) (hH : H.WellFormed) :
    (G.prod H).WellFormed := by
  intro x hx
  obtain ⟨e, he, f, hf, rfl⟩ := mem_prod_edges.mp hx
  obtain ⟨he1, he2⟩ := hG e he
  obtain ⟨hf1, hf2⟩ := hH f hf
  change f.1 + H.nU * e.1 < G.nU * H.nU ∧ f.2.1 + H.nV * e.2.1 < G.nV * H.nV
  constructor <;> nlinarith

/-- The trivial game is well formed. -/
private theorem unit_wellFormed : unit.WellFormed := by
  intro e he
  cases he with
  | head => exact ⟨Nat.one_pos, Nat.one_pos⟩
  | tail _ h => cases h

/-- **Powers of well-formed games are well formed.** `G.pow k` is well formed for every `k`. -/
theorem pow_wellFormed (G : IGame) (hG : G.WellFormed) (k : ℕ) : (G.pow k).WellFormed := by
  induction k with
  | zero => exact unit_wellFormed
  | succ k ih => exact prod_wellFormed _ _ hG ih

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

/-- The trivial game is satisfiable. -/
private theorem unit_satisfiable : unit.Satisfiable := by
  refine ⟨fun _ => (0 : Fin 1), fun _ => (0 : Fin 1), ?_⟩
  intro e he
  cases he with
  | head => rfl
  | tail _ h => cases h

/-- **Powers of satisfiable games are satisfiable.** If `G` is well formed and satisfiable, so
is `G.pow k` for every `k`. -/
theorem pow_satisfiable (G : IGame) (hG : G.WellFormed) (hGs : G.Satisfiable) (k : ℕ) :
    (G.pow k).Satisfiable := by
  induction k with
  | zero => exact unit_satisfiable
  | succ k ih => exact prod_satisfiable _ _ (pow_wellFormed G hG k) hGs ih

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

end IGame

end Cslib.Complexity.Hastad
