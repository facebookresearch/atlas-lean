/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Pipeline
public import CSLibExt.Complexity.Hastad.LongCode.Count
public import MathlibExt.Analysis.Fourier.ProjectedThreeQueryDecoding
public import CSLibExt.Complexity.Hastad.LongCode.Labeling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Håstad's system of equations on a projection game

The equations of `hastadSys p q G` on the edge `(u, v, π)` are the local equations of
`localTests p q G.LA G.LB π` on the folded tables `tableB G a u` and `tableA G a v` that an
assignment `a` gives to the left vertex `u` and the right vertex `v`. This file proves:

* each equation has three distinct variables below `numVars G`;
* the satisfied equations and the equations decompose as sums over the edges;
* the assignment `labelAssign G σ τ` of the dictator long codes of labelings `σ`, `τ` makes the
  test on a passing edge accept with probability `1 - ρ`;
* soundness: if the tests accept with average probability above `1/2 + κ`, decoding the tables
  by their Fourier weights gives labelings passing at least `16 ρ κ² |edges|` edges.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Lemmas 5.1-5.3 and Theorem 5.4; S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, Cambridge University Press 2009, §22.5, Lemma 22.17.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad.LongCode

open Finset BooleanAnalysis.ProjectedTest BooleanAnalysis.ProjectedTest.Decoding
open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
open scoped BigOperators

/-- **Right table of a vertex.** Entry `j` of the folded table of the right vertex `v` under the
assignment `a`: the bit of `a` at `varA G v j` (`false` past the end of `a`). -/
def tableA (G : IGame) (a : List Bool) (v : ℕ) (j : ℕ) : Bool := a.getD (varA G v j) false

/-- **Left table of a vertex.** Entry `i` of the folded table of the left vertex `u` under the
assignment `a`: the bit of `a` at `varB G u i` (`false` past the end of `a`). -/
def tableB (G : IGame) (a : List Bool) (u : ℕ) (i : ℕ) : Bool := a.getD (varB G u i) false

/-- **Satisfied equations edge by edge.** The number of equations of `hastadSys p q G` satisfied
by `a` is the sum over the edges `(u, v, π)` of the number of local equations `(j, i₁, i₂, b)` of
`localTests p q G.LA G.LB π` with `tableA G a v j ⊕ tableB G a u i₁ ⊕ tableB G a u i₂ = b`. -/
theorem satCount_eq (p q : ℕ) (G : IGame) (a : List Bool) :
    (xorSysSatCount (hastadSys p q G) a : ℝ) = (G.edges.map fun e =>
      ((((localTests p q G.LA G.LB e.2.2).filter fun t =>
        decide ((tableA G a e.2.1 t.1 ^^ tableB G a e.1 t.2.1 ^^ tableB G a e.1 t.2.2.1) =
          t.2.2.2)).length : ℕ) : ℝ)).sum := by
  unfold xorSysSatCount hastadSys
  rw [List.filter_flatMap, List.length_flatMap, Nat.cast_list_sum, List.map_map]
  congr 1; apply List.map_congr_left; intro e _
  simp only [Function.comp_apply, List.filter_map, List.length_map]
  rfl

/-- **Size of Håstad's system edge by edge.** `|hastadSys p q G|` is the sum over the edges
`(u, v, π)` of `|localTests p q G.LA G.LB π|`. -/
theorem length_eq (p q : ℕ) (G : IGame) :
    ((hastadSys p q G).length : ℝ) =
      (G.edges.map fun e => ((localTests p q G.LA G.LB e.2.2).length : ℝ)).sum := by
  unfold hastadSys
  rw [List.length_flatMap, Nat.cast_list_sum, List.map_map]
  congr 1; apply List.map_congr_left; intro e _
  simp

private theorem mem_localTests {p q n m : ℕ} {π : Fin n → Fin m} {t : ℕ × ℕ × ℕ × Bool}
    (ht : t ∈ localTests p q n m π) :
    t.1 < 2 ^ (m - 1) ∧ t.2.1 < 2 ^ (n - 1) ∧ t.2.2.1 < 2 ^ (n - 1) ∧ t.2.1 ≠ t.2.2.1 := by
  unfold localTests at ht
  simp only [List.mem_flatMap] at ht
  obtain ⟨_, _, _, _, _, _, ht⟩ := ht
  unfold localBlock at ht
  split_ifs at ht with hd
  · simp at ht
  · rw [List.mem_replicate] at ht
    obtain ⟨-, rfl⟩ := ht
    exact ⟨foldIndex_lt _, foldIndex_lt _, foldIndex_lt _, hd⟩

/-- **Shape of the equations.** In a well-formed game every equation `x₁ ⊕ x₂ ⊕ x₃ = b` of
`hastadSys p q G` has three distinct variables, each below `numVars G`. -/
theorem sys_wellFormed (p q : ℕ) (G : IGame) (hG : G.WellFormed) :
    ∀ c ∈ hastadSys p q G, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3 ∧
        c.x1 < numVars G ∧ c.x2 < numVars G ∧ c.x3 < numVars G := by
  intro c hc
  unfold hastadSys at hc
  simp only [List.mem_flatMap, List.mem_map] at hc
  obtain ⟨e, he, t, ht, rfl⟩ := hc
  obtain ⟨hj, hi1, hi2, hne⟩ := mem_localTests ht
  obtain ⟨hu, hv⟩ := hG e he
  have hB1 : varB G e.1 t.2.1 < G.nU * blkB G := by
    unfold varB; unfold blkB
    calc e.1 * 2 ^ (G.LA - 1) + t.2.1 < e.1 * 2 ^ (G.LA - 1) + 2 ^ (G.LA - 1) := by omega
      _ = (e.1 + 1) * 2 ^ (G.LA - 1) := by ring
      _ ≤ G.nU * 2 ^ (G.LA - 1) := Nat.mul_le_mul_right _ hu
  have hB2 : varB G e.1 t.2.2.1 < G.nU * blkB G := by
    unfold varB; unfold blkB
    calc e.1 * 2 ^ (G.LA - 1) + t.2.2.1 < e.1 * 2 ^ (G.LA - 1) + 2 ^ (G.LA - 1) := by omega
      _ = (e.1 + 1) * 2 ^ (G.LA - 1) := by ring
      _ ≤ G.nU * 2 ^ (G.LA - 1) := Nat.mul_le_mul_right _ hu
  have hA : varA G e.2.1 t.1 < numVars G := by
    unfold varA numVars; unfold blkA
    have : e.2.1 * 2 ^ (G.LB - 1) + t.1 < G.nV * 2 ^ (G.LB - 1) :=
      calc e.2.1 * 2 ^ (G.LB - 1) + t.1 < e.2.1 * 2 ^ (G.LB - 1) + 2 ^ (G.LB - 1) := by omega
        _ = (e.2.1 + 1) * 2 ^ (G.LB - 1) := by ring
        _ ≤ G.nV * 2 ^ (G.LB - 1) := Nat.mul_le_mul_right _ hv
    omega
  have hA' : G.nU * blkB G ≤ varA G e.2.1 t.1 := by unfold varA; omega
  have hN : G.nU * blkB G ≤ numVars G := by unfold numVars; omega
  refine ⟨by simp only; omega, by simp only; omega, ?_, hA, by simp only; omega,
    by simp only; omega⟩
  simp only [varB]; omega

/-- **Bit of the dictator assignment.** For labelings `σ`, `τ`, variable `k`: if
`k = u · blkB G + i` with `i < blkB G` is a left entry, entry `i` of the folded long code of
`σ u`; otherwise, with `k - G.nU · blkB G = v · blkA G + j`, entry `j` of that of `τ v`. -/
def assignBit (G : IGame) (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB) (k : ℕ) : Bool :=
  if k < G.nU * blkB G then dictTable G.LA (σ (k / blkB G)) (k % blkB G)
  else dictTable G.LB (τ ((k - G.nU * blkB G) / blkA G)) ((k - G.nU * blkB G) % blkA G)

/-- **Dictator assignment.** The bitstring of length `numVars G` whose bit `k` is
`assignBit G σ τ k`: every table is the folded long code of its vertex's label. -/
def labelAssign (G : IGame) (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB) : List Bool :=
  List.ofFn fun k : Fin (numVars G) => assignBit G σ τ k

private theorem getD_labelAssign (G : IGame) (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB) {k : ℕ}
    (hk : k < numVars G) : (labelAssign G σ τ).getD k false = assignBit G σ τ k := by
  simp [labelAssign, List.getD_eq_getElem?_getD, hk]

private theorem tableB_labelAssign (G : IGame) (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB) {u i : ℕ}
    (hu : u < G.nU) (hi : i < blkB G) :
    tableB G (labelAssign G σ τ) u i = dictTable G.LA (σ u) i := by
  have hB : 0 < blkB G := by unfold blkB; positivity
  have hlt : varB G u i < G.nU * blkB G := by
    unfold varB
    calc u * blkB G + i < u * blkB G + blkB G := by omega
      _ = (u + 1) * blkB G := by ring
      _ ≤ G.nU * blkB G := Nat.mul_le_mul_right _ hu
  have hN : G.nU * blkB G ≤ numVars G := by unfold numVars; omega
  unfold tableB; rw [getD_labelAssign G σ τ (by omega), assignBit, ite_eq_left hlt]
  have h1 : varB G u i / blkB G = u := by
    unfold varB; rw [add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hi, zero_add]
  have h2 : varB G u i % blkB G = i := by
    unfold varB; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [h1, h2]

private theorem tableA_labelAssign (G : IGame) (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB) {v j : ℕ}
    (hv : v < G.nV) (hj : j < blkA G) :
    tableA G (labelAssign G σ τ) v j = dictTable G.LB (τ v) j := by
  have hA : 0 < blkA G := by unfold blkA; positivity
  have hlt : varA G v j < numVars G := by
    unfold varA numVars
    have : v * blkA G + j < G.nV * blkA G :=
      calc v * blkA G + j < v * blkA G + blkA G := by omega
        _ = (v + 1) * blkA G := by ring
        _ ≤ G.nV * blkA G := Nat.mul_le_mul_right _ hv
    omega
  unfold tableA; rw [getD_labelAssign G σ τ hlt, assignBit, ite_eq_right (by unfold varA; omega)]
  have h0 : varA G v j - G.nU * blkB G = v * blkA G + j := by unfold varA; omega
  rw [h0, add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hj, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- **Completeness on a passing edge.** If the edge `(u, v, π)` of a well-formed game passes under
`σ`, `τ`, then under `labelAssign G σ τ` Håstad's test on it accepts with probability `1 - ρ`. -/
theorem acceptance_labelAssign (G : IGame) (hG : G.WellFormed) (σ : ℕ → Fin G.LA)
    (τ : ℕ → Fin G.LB) (e : ℕ × ℕ × (Fin G.LA → Fin G.LB)) (he : e ∈ G.edges)
    (hpass : G.passes σ τ e = true) (ρ : ℝ) :
    acceptance ρ e.2.2 (foldTable (tableB G (labelAssign G σ τ) e.1))
      (foldTable (tableA G (labelAssign G σ τ) e.2.1)) = 1 - ρ := by
  obtain ⟨hu, hv⟩ := hG e he
  have hB : foldTable (tableB G (labelAssign G σ τ) e.1) = fun x => x (σ e.1) := by
    funext x
    rw [← foldTable_dictTable (σ e.1) x]
    unfold foldTable
    rw [tableB_labelAssign G σ τ hu (foldIndex_lt x)]
  have hA : foldTable (tableA G (labelAssign G σ τ) e.2.1) = fun y => y (e.2.2 (σ e.1)) := by
    have hp : e.2.2 (σ e.1) = τ e.2.1 := of_decide_eq_true hpass
    funext y
    rw [hp, ← foldTable_dictTable (τ e.2.1) y]
    unfold foldTable
    rw [tableA_labelAssign G σ τ hv (foldIndex_lt y)]
  rw [hB, hA]
  exact long_code_completeness ρ e.2.2 (σ e.1)

private theorem coefficient_foldTable_empty {n : ℕ} (hn : 0 < n) (T : ℕ → Bool) :
    coefficient ℝ (foldTable (n := n) T) ∅ = 0 :=
  coefficient_empty_of_folded _ fun x => foldTable_not hn T x

private theorem sum_decodeWeight_foldTable {n : ℕ} (hn : 0 < n) (T : ℕ → Bool) :
    ∑ a, decodeWeight (foldTable (n := n) T) a = 1 := by
  rw [sum_decodeWeight, sum_coefficient_sq, coefficient_foldTable_empty hn]; ring

private theorem list_sum_affine {γ : Type*} (l : List γ) (f : γ → ℝ) (c d : ℝ) :
    (l.map fun e => c * (f e - d)).sum = c * ((l.map f).sum - l.length * d) := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

/-- **Soundness of Håstad's test.** Let `G` be well formed with at least one edge, `n, m ≥ 1`,
`0 < ρ ≤ 1/2` and `κ > 0`. If the acceptance probabilities of the test on the tables of `a`
sum to more than `(1/2 + κ) |edges|`, then some labelings `σ`, `τ` pass at least
`16 ρ κ² |edges|` edges. -/
theorem soundness_core (G : IGame) (hG : G.WellFormed) (hE : 0 < G.edges.length)
    (hn : 0 < G.LA) (hm : 0 < G.LB) (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) (κ : ℝ) (hκ : 0 < κ)
    (a : List Bool)
    (hacc : (1 / 2 + κ) * G.edges.length < (G.edges.map fun e => acceptance ρ e.2.2
      (foldTable (tableB G a e.1)) (foldTable (tableA G a e.2.1))).sum) :
    ∃ σ τ, 16 * ρ * κ ^ 2 * G.edges.length ≤ (G.passCount σ τ : ℝ) := by
  set E : ℝ := (G.edges.length : ℝ) with hEdef
  have hEpos : (0 : ℝ) < E := by rw [hEdef]; exact_mod_cast hE
  let P : ℕ → Fin G.LA → ℝ := fun u => decodeWeight (foldTable (tableB G a u))
  let Q : ℕ → Fin G.LB → ℝ := fun v => decodeWeight (foldTable (tableA G a v))
  obtain ⟨σ, τ, hlab⟩ := exists_labeling_ge_expectation (⟨0, hn⟩ : Fin G.LA)
    (⟨0, hm⟩ : Fin G.LB) G.nU G.nV P Q (fun _ _ => decodeWeight_nonneg _ _)
    (fun _ => sum_decodeWeight_foldTable hn _)
    (fun _ _ => decodeWeight_nonneg _ _) (fun _ => sum_decodeWeight_foldTable hm _)
    G.edges (·.1) (·.2.1) hG (fun e a b => if e.2.2 a = b then 1 else 0)
  refine ⟨σ, τ, ?_⟩
  have hpc : (G.passCount σ τ : ℝ) =
      (G.edges.map fun e => if e.2.2 (σ e.1) = τ e.2.1 then (1 : ℝ) else 0).sum := by
    unfold IGame.passCount; rw [List.length_filter_eq_sum_map_ite]; simp [IGame.passes]
  let X : ℕ × ℕ × (Fin G.LA → Fin G.LB) → ℝ := fun e =>
    ∑ S ∈ (univ : Finset (Finset (Fin G.LA))).erase ∅, (1 - 2 * ρ) ^ S.card *
      coefficient ℝ (foldTable (tableB G a e.1)) S ^ 2 *
      coefficient ℝ (foldTable (tableA G a e.2.1)) (parityImage e.2.2 S)
  have hX : ∀ e ∈ G.edges, 2 * (acceptance ρ e.2.2 (foldTable (tableB G a e.1))
      (foldTable (tableA G a e.2.1)) - 1 / 2) ≤ X e := by
    intro e _
    exact folded_bound ρ _ e.2.2 _ _ (fun x => foldTable_not hn _ x) (by linarith)
  have hpass : ∀ e ∈ G.edges, 4 * ρ * max (X e) 0 ^ 2 ≤
      ∑ a, ∑ b, P e.1 a * Q e.2.1 b * (if e.2.2 a = b then 1 else 0) := by
    intro e _
    have := decode_agreement_ge ρ h0 h1 e.2.2 (foldTable (tableB G a e.1))
      (foldTable (tableA G a e.2.1)) (coefficient_foldTable_empty hm _)
    refine this.trans (le_of_eq ?_)
    apply sum_congr rfl; intro x _
    simp [mul_ite, P, Q]
  have s1 : 4 * ρ * (G.edges.map fun e => max (X e) 0 ^ 2).sum ≤ (G.passCount σ τ : ℝ) := by
    rw [hpc, ← List.sum_map_mul_left]
    exact (List.sum_le_sum hpass).trans hlab
  have s2 : 2 * κ * E < (G.edges.map fun e => max (X e) 0).sum := by
    have t1 : (G.edges.map fun e => 2 * (acceptance ρ e.2.2 (foldTable (tableB G a e.1))
        (foldTable (tableA G a e.2.1)) - 1 / 2)).sum ≤ (G.edges.map fun e => max (X e) 0).sum :=
      List.sum_le_sum fun e he => (hX e he).trans (le_max_left _ _)
    have t2 : (G.edges.map fun e => 2 * (acceptance ρ e.2.2 (foldTable (tableB G a e.1))
        (foldTable (tableA G a e.2.1)) - 1 / 2)).sum = 2 * ((G.edges.map fun e =>
          acceptance ρ e.2.2 (foldTable (tableB G a e.1)) (foldTable (tableA G a e.2.1))).sum -
          E / 2) := by
      rw [list_sum_affine, hEdef]; ring
    rw [t2] at t1; nlinarith
  have s3 := List.sq_sum_map_le_length_mul_sum_map_sq G.edges fun e => max (X e) 0
  rw [← hEdef] at s3
  have s4 : (2 * κ * E) ^ 2 ≤ (G.edges.map fun e => max (X e) 0).sum ^ 2 :=
    pow_le_pow_left₀ (by positivity) s2.le 2
  have s5 : 4 * κ ^ 2 * E ≤ (G.edges.map fun e => max (X e) 0 ^ 2).sum := by
    have : E * (4 * κ ^ 2 * E) ≤ E * (G.edges.map fun e => max (X e) 0 ^ 2).sum := by
      nlinarith
    exact le_of_mul_le_mul_left this hEpos
  nlinarith

end Cslib.Complexity.Hastad.LongCode
