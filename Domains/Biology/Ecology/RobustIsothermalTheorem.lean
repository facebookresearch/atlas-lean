/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.IsothermalTheorem
public import Domains.Biology.PopulationGenetics.Moran
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The robust isothermal theorem

On a weighted directed graph with `N ≥ 1` vertices and nonnegative weights whose cuts are nearly
balanced, in the sense that the weights `w_O(S)` and `w_I(S)` of the edges leaving and entering
every set `S` other than `∅` and `V` have ratio within `ε < 1` of `1`, the fixation probability of
a mutant of fitness `r` in the Moran process differs from the well-mixed value
`ρ_N(r) = (1 - r⁻¹) / (1 - r⁻ᴺ)`, with `ρ_N(1) = 1 / N`, by at most `ε`, for every `r > 0` (Adlam
and Nowak). Irreducible doubly stochastic graphs give the case `ε = 0`.

## Main definitions

* `IsEdgeFixationFunction`: the absorption equations of the Moran process in which an edge is
  chosen with probability proportional to its weight and the fitness of its origin; when the rows
  of the weight matrix sum to `1` they are `IsFixationFunction`.
* `outWeight`, `inWeight`: the weights of the edges leaving and entering a set.

## Main results

* `robust_isothermal_theorem`: for nonnegative weights with rows summing to `1` and
  `|w_O(S) / w_I(S) - 1| ≤ ε < 1` for every set `S` other than `∅` and `V`, every `r > 0` gives a
  solution of the absorption equations, and every solution is within `ε` of `ρ_N(r)` at every
  vertex and on average.
* `robust_isothermal_theorem_edge`: the same for edge sampling with any nonnegative weights.
* `isothermal_theorem`: for irreducible doubly stochastic weights, every `r > 0`, `r = 1`
  included, gives a solution, and every solution equals the well-mixed fixation probability from
  `|S|` mutants at every set `S`.
* `moranFixation_one_sub_le_log`: `ρ_N(β) - ρ_N(α) ≤ log (β / α)` for `N ≥ 1` and `0 < α ≤ β`.

## Implementation notes

The absorption equations have exactly one solution when every set other than `∅` and `V` has an
edge leaving it: a maximum principle (`nonpos_of_sub`) gives uniqueness, and the linear map of the
system, injective on a finite-dimensional space, is surjective. For `g(S) = ρ_N(β, |S|)`, the
fixation probability of the birth-death chain with forward bias `β`, the one-step change is
`(Δ / E) (r w_O(S) - β w_I(S))` with `Δ > 0`, because only the edges across the cut change the
number of mutants. So `g` lies below the fixation probability when `β w_I(S) ≤ r w_O(S)` for every
`S`, and above it when `r w_O(S) ≤ β w_I(S)`. The hypothesis applied to `S` and to its complement
puts `w_O(S) / w_I(S)` between `1 / (1 + ε)` and `1 + ε`, which gives the comparisons with
`β = r / (1 + ε)` and `β = r (1 + ε)`; the logarithmic bound then gives `log (1 + ε) ≤ ε`.

## References

* B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
  populations", Sci. Rep. 4 (2014) 6692.
* E. Lieberman, C. Hauert and M. A. Nowak, "Evolutionary dynamics on graphs", Nature 433 (2005)
  312–316.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Ecology.RobustIsothermalTheorem

open WantedExt.Biology.Ecology.IsothermalTheoremWanted (fitness totalFitness replace
  IsFixationFunction)
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation moranFixation_self
  moranFixation_zero)

variable {N : ℕ}

/-! ### The model -/

-- The total weight `∑_{i,j} f_i w_ij` of the edges, each weighted by the fitness of its origin.
noncomputable def edgeTotal (r : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) : ℝ :=
  ∑ i, ∑ j, fitness r S i * W i j

/-- **Absorption equations of the Moran process with edge sampling.** For a real `N × N` matrix
`W`, a real `r` and a function `φ` on the sets of vertices, `φ ∅ = 0`, `φ V = 1` and, for every
other set `S`, `φ(S) = ∑_{i,j} (f_i w_ij / ∑_{k,l} f_k w_kl) φ(S after i replaces j)`, where
`f_i = r` for `i ∈ S` and `f_i = 1` otherwise, "`i` replaces `j`" gives `j` the type of `i`, and
`x / 0` is read as `0`. When the entries of `W` are nonnegative, one of them is positive and
`r > 0`, the weights are the probabilities of one step of the process in which an edge `(i, j)` is
chosen with probability proportional to `f_i w_ij` and `j` takes the type of `i`; when every row of
`W` sums to `1`, these are the absorption equations of the Moran process on `W`
(`IsFixationFunction`).

Source: introduced here, for the generalized Moran process of B. Adlam and M. A. Nowak,
"Universality of fixation probabilities in randomly structured populations", Sci. Rep. 4 (2014)
6692, Supplementary Information, Section 3 (the version read: the Supplementary Information file
of the published article), which is stated there for directed graphs with nonnegative edge weights
and `r > 0`. -/
def IsEdgeFixationFunction (r : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (φ : Finset (Fin N) → ℝ) :
    Prop :=
  φ ∅ = 0 ∧ φ univ = 1 ∧ ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ →
    φ S = ∑ i, ∑ j, fitness r S i * W i j / edgeTotal r W S * φ (replace S i j)

/-- **Weight of the edges leaving a set.** For a real `N × N` matrix `W` and a set `S` of
vertices, `w_O(S) = ∑_{i ∈ S} ∑_{j ∉ S} w_ij`.

Source: B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, eq. (1.7) (the version read: the
Supplementary Information file of the published article). -/
def outWeight (W : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j

/-- **Weight of the edges entering a set.** For a real `N × N` matrix `W` and a set `S` of
vertices, `w_I(S) = ∑_{i ∉ S} ∑_{j ∈ S} w_ij`.

Source: B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, eq. (1.7) (the version read: the
Supplementary Information file of the published article). -/
def inWeight (W : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) : ℝ :=
  ∑ i ∈ Sᶜ, ∑ j ∈ S, W i j

-- The edges leaving `S` are those entering its complement.
theorem outWeight_eq_inWeight_compl (W : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) :
    outWeight W S = inWeight W Sᶜ := by
  simp [outWeight, inWeight]

section Basic

variable {r : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}

private theorem fitness_pos (hr : 0 < r) (S : Finset (Fin N)) (i : Fin N) :
    0 < fitness r S i := by
  unfold fitness
  split_ifs <;> positivity

-- With rows summing to `1`, the edge total is the total fitness.
theorem edgeTotal_eq_totalFitness (hrow : ∀ i, ∑ j, W i j = 1) (S : Finset (Fin N)) :
    edgeTotal r W S = totalFitness r S := by
  simp only [edgeTotal, totalFitness, ← mul_sum, hrow, mul_one]

-- With rows summing to `1`, the two systems of absorption equations agree.
theorem isEdgeFixationFunction_iff (hrow : ∀ i, ∑ j, W i j = 1) (φ : Finset (Fin N) → ℝ) :
    IsEdgeFixationFunction r W φ ↔ IsFixationFunction r W φ := by
  unfold IsEdgeFixationFunction IsFixationFunction
  simp only [edgeTotal_eq_totalFitness hrow]
  have : ∀ S : Finset (Fin N),
      ∑ i, ∑ j, fitness r S i * W i j / totalFitness r S * φ (replace S i j) =
        ∑ i, ∑ j, fitness r S i / totalFitness r S * W i j * φ (replace S i j) := fun S =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [this]

-- A set other than `∅` and `V` with an edge leaving it has a positive edge total.
private theorem edgeTotal_pos (hr : 0 < r) (hW : ∀ i j, 0 ≤ W i j) {S : Finset (Fin N)}
    {i j : Fin N} (hij : 0 < W i j) : 0 < edgeTotal r W S := by
  unfold edgeTotal
  have hterm : ∀ a b, 0 ≤ fitness r S a * W a b := fun a b =>
    mul_nonneg (fitness_pos hr S a).le (hW a b)
  calc (0 : ℝ) < fitness r S i * W i j := mul_pos (fitness_pos hr S i) hij
    _ ≤ ∑ b, fitness r S i * W i b := single_le_sum (fun b _ => hterm i b) (mem_univ j)
    _ ≤ ∑ a, ∑ b, fitness r S a * W a b :=
        single_le_sum (f := fun a => ∑ b, fitness r S a * W a b)
          (fun a _ => sum_nonneg fun b _ => hterm a b) (mem_univ i)

-- The one-step weights sum to `1`.
private theorem sum_edge_weights (hr : 0 < r) (hW : ∀ i j, 0 ≤ W i j) {S : Finset (Fin N)}
    {i j : Fin N} (hij : 0 < W i j) :
    ∑ a, ∑ b, fitness r S a * W a b / edgeTotal r W S = 1 := by
  simp only [← sum_div]
  exact div_self (edgeTotal_pos hr hW hij).ne'

end Basic

/-! ### A maximum principle -/

section Maximum

variable {r : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}

-- Every set other than `∅` and `V` has an edge to a vertex outside it.
def HasOutEdges (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, 0 < W i j

-- A function below its one-step averages, nonpositive at `∅` and `V`, is nonpositive.
theorem nonpos_of_sub (hr : 0 < r) (hW : ∀ i j, 0 ≤ W i j) (hout : HasOutEdges W)
    {d : Finset (Fin N) → ℝ} (h0 : d ∅ ≤ 0) (hU : d univ ≤ 0)
    (hd : ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ →
      d S ≤ ∑ i, ∑ j, fitness r S i * W i j / edgeTotal r W S * d (replace S i j))
    (S : Finset (Fin N)) : d S ≤ 0 := by
  classical
  obtain ⟨A, _, hA⟩ := exists_max_image (univ : Finset (Finset (Fin N))) d univ_nonempty
  set K := (univ : Finset (Finset (Fin N))).filter (fun T => d T = d A) with hKdef
  have hK : K.Nonempty := ⟨A, by simp [K]⟩
  obtain ⟨B, hB, hcard⟩ := exists_max_image K Finset.card hK
  have heq : d B = d A := (mem_filter.mp hB).2
  have hmax (T : Finset (Fin N)) : d T ≤ d B := by simpa only [heq] using hA T (mem_univ T)
  have hle : d B ≤ 0 := by
    by_contra! hpos
    have hB0 : B ≠ ∅ := by intro h; rw [h] at hpos; linarith
    have hBU : B ≠ univ := by intro h; rw [h] at hpos; linarith
    obtain ⟨i, hi, j, hj, hij⟩ := hout B hB0 hBU
    set q := fun a b => fitness r B a * W a b / edgeTotal r W B with hq
    have hE := edgeTotal_pos (S := B) hr hW hij
    have hqnn : ∀ a b, 0 ≤ q a b := fun a b =>
      div_nonneg (mul_nonneg (fitness_pos hr B a).le (hW a b)) hE.le
    have hs : ∑ a, ∑ b, q a b = 1 := sum_edge_weights hr hW hij
    have hn : ∀ a b, 0 ≤ q a b * (d B - d (replace B a b)) := fun a b =>
      mul_nonneg (hqnn a b) (sub_nonneg.mpr (hmax _))
    have hz : ∑ a, ∑ b, q a b * (d B - d (replace B a b)) = 0 := by
      apply le_antisymm _ (sum_nonneg fun a _ => sum_nonneg fun b _ => hn a b)
      have : ∑ a, ∑ b, q a b * (d B - d (replace B a b)) =
          d B - ∑ a, ∑ b, q a b * d (replace B a b) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
      rw [this]
      linarith [hd B hB0 hBU]
    have hzi : ∑ b, q i b * (d B - d (replace B i b)) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg fun b _ => hn a b)).mp hz i (mem_univ i)
    have hzij : q i j * (d B - d (replace B i j)) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun b _ => hn i b)).mp hzi j (mem_univ j)
    have hqij : 0 < q i j := div_pos (mul_pos (fitness_pos hr B i) hij) hE
    have he : d (insert j B) = d B := by
      have hd' := (mul_eq_zero.mp hzij).resolve_left hqij.ne'
      have : replace B i j = insert j B := by simp [replace, hi]
      rw [this] at hd'
      linarith
    have hm : insert j B ∈ K := by simp [K, he, heq]
    have hc := hcard (insert j B) hm
    rw [card_insert_of_notMem hj] at hc
    omega
  exact (hmax S).trans hle

-- Two solutions of the absorption equations agree.
theorem eq_of_isEdgeFixationFunction (hr : 0 < r) (hW : ∀ i j, 0 ≤ W i j)
    (hout : HasOutEdges W) {φ ψ : Finset (Fin N) → ℝ} (hφ : IsEdgeFixationFunction r W φ)
    (hψ : IsEdgeFixationFunction r W ψ) : φ = ψ := by
  have key : ∀ {φ ψ : Finset (Fin N) → ℝ}, IsEdgeFixationFunction r W φ →
      IsEdgeFixationFunction r W ψ → ∀ S, φ S - ψ S ≤ 0 := by
    intro φ ψ hφ hψ
    refine nonpos_of_sub hr hW hout (d := fun S => φ S - ψ S) (by simp [hφ.1, hψ.1])
      (by simp [hφ.2.1, hψ.2.1]) fun S h0 hU => ?_
    rw [hφ.2.2 S h0 hU, hψ.2.2 S h0 hU]
    simp_rw [mul_sub, sum_sub_distrib]
    exact le_rfl
  funext S
  linarith [key hφ hψ S, key hψ hφ S]

-- The absorption equations have a solution.
theorem exists_isEdgeFixationFunction (hN : 0 < N) (hr : 0 < r) (hW : ∀ i j, 0 ≤ W i j)
    (hout : HasOutEdges W) : ∃ φ, IsEdgeFixationFunction r W φ := by
  classical
  -- the linear map of the system
  let L : (Finset (Fin N) → ℝ) →ₗ[ℝ] (Finset (Fin N) → ℝ) :=
    { toFun := fun φ S => if S = ∅ ∨ S = univ then φ S else
        φ S - ∑ i, ∑ j, fitness r S i * W i j / edgeTotal r W S * φ (replace S i j)
      map_add' := fun φ ψ => by
        funext S
        simp only [Pi.add_apply]
        split_ifs
        · rfl
        · have h : ∑ i, ∑ j, fitness r S i * W i j / edgeTotal r W S *
              (φ (replace S i j) + ψ (replace S i j)) =
              ∑ i, ∑ j, fitness r S i * W i j / edgeTotal r W S * φ (replace S i j) +
              ∑ i, ∑ j, fitness r S i * W i j / edgeTotal r W S * ψ (replace S i j) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib]
            exact sum_congr rfl fun j _ => by ring
          rw [h]
          ring
      map_smul' := fun c φ => by
        funext S
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · rfl
        · rw [mul_sub, mul_sum]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    have hval : ∀ S, L φ S = 0 := fun S => congrFun hφ S
    have h0 : φ ∅ = 0 := by simpa [L] using hval ∅
    have hU : φ univ = 0 := by simpa [L] using hval univ
    have hharm : ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ →
        φ S = ∑ i, ∑ j, fitness r S i * W i j / edgeTotal r W S * φ (replace S i j) := by
      intro S hS0 hSU
      have := hval S
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hS0, hSU, or_self, ↓reduceIte] at this
      linarith
    have hle : ∀ S, φ S ≤ 0 := nonpos_of_sub hr hW hout h0.le hU.le fun S h1 h2 =>
      (hharm S h1 h2).le
    have hge : ∀ S, -φ S ≤ 0 := nonpos_of_sub (d := fun S => -φ S) hr hW hout (by simp [h0])
      (by simp [hU]) fun S h1 h2 => by
        rw [hharm S h1 h2]
        simp_rw [mul_neg, sum_neg_distrib]
        exact le_rfl
    funext S
    change φ S = 0
    exact le_antisymm (hle S) (by linarith [hge S])
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨φ, hφ⟩ := hsurj fun S => if S = univ then 1 else 0
  have hne : (∅ : Finset (Fin N)) ≠ univ := by
    intro h
    have := congrArg card h
    simp at this
    omega
  have hval : ∀ S, L φ S = if S = univ then 1 else 0 := fun S => congrFun hφ S
  refine ⟨φ, ?_, ?_, fun S hS0 hSU => ?_⟩
  · simpa [L, hne] using hval ∅
  · simpa [L] using hval univ
  · have := hval S
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hS0, hSU, or_self, ↓reduceIte] at this
    linarith

end Maximum

/-! ### Functions of the number of mutants -/

section Drift

variable {r : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}

-- The one-step change of a function of the number of mutants, summed over the edges: only the
-- edges across the cut change the number, by `+1` along the edges leaving `S` and by `-1` along
-- those entering it.
private theorem sum_mul_sub_card (S : Finset (Fin N)) (g : ℕ → ℝ) :
    ∑ i, ∑ j, fitness r S i * W i j * (g #(replace S i j) - g #S) =
      r * (g (#S + 1) - g #S) * outWeight W S + (g (#S - 1) - g #S) * inWeight W S := by
  classical
  have hsplit : ∀ i j, fitness r S i * W i j * (g #(replace S i j) - g #S) =
      (if i ∈ S ∧ j ∉ S then r * (g (#S + 1) - g #S) * W i j else 0) +
        (if i ∉ S ∧ j ∈ S then (g (#S - 1) - g #S) * W i j else 0) := by
    intro i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [fitness, replace, hi, hj, insert_eq_of_mem hj]
    · simp only [fitness, replace, hi, hj, ↓reduceIte, card_insert_of_notMem hj, not_false_eq_true,
        and_self, not_true_eq_false]
      ring
    · simp only [fitness, replace, hi, hj, ↓reduceIte, card_erase_of_mem hj, not_false_eq_true,
        and_self, not_true_eq_false]
      ring
    · simp [fitness, replace, hi, hj]
  simp_rw [hsplit, sum_add_distrib]
  congr 1
  · rw [outWeight, mul_sum]
    rw [← sum_add_sum_compl S]
    have h1 : ∑ i ∈ Sᶜ, ∑ j, (if i ∈ S ∧ j ∉ S then r * (g (#S + 1) - g #S) * W i j else 0) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j _ => by simp [(mem_compl.mp hi)]
    rw [h1, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_sum_compl S, mul_sum]
    have h2 : ∑ j ∈ S, (if i ∈ S ∧ j ∉ S then r * (g (#S + 1) - g #S) * W i j else 0) = 0 :=
      sum_eq_zero fun j hj => by simp [hj]
    rw [h2, zero_add]
    exact sum_congr rfl fun j hj => by simp [hi, mem_compl.mp hj]
  · rw [inWeight, mul_sum]
    rw [← sum_add_sum_compl S]
    have h1 : ∑ i ∈ S, ∑ j, (if i ∉ S ∧ j ∈ S then (g (#S - 1) - g #S) * W i j else 0) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j _ => by simp [hi]
    rw [h1, zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_sum_compl S, mul_sum]
    have h2 : ∑ j ∈ Sᶜ, (if i ∉ S ∧ j ∈ S then (g (#S - 1) - g #S) * W i j else 0) = 0 :=
      sum_eq_zero fun j hj => by simp [mem_compl.mp hj]
    rw [h2, add_zero]
    exact sum_congr rfl fun j hj => by simp [mem_compl.mp hi, hj]

end Drift

/-! ### The Moran fixation probability -/

section MoranFixation

variable {β : ℝ}

-- The increments of the fixation probability of the birth-death chain: `g(k) - g(k - 1)` is `β`
-- times `g(k + 1) - g(k)`, and they are positive.
private theorem moranFixation_succ_sub_pos (hβ : 0 < β) {N k : ℕ} (hk : k < N) :
    0 < moranFixation β N (k + 1) - moranFixation β N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold moranFixation
  split_ifs with h1
  · push_cast
    rw [← sub_div]
    exact div_pos (by linarith) hN
  · have hβ' : 0 < β⁻¹ := inv_pos.mpr hβ
    rw [← sub_div]
    have hnum : 1 - β⁻¹ ^ (k + 1) - (1 - β⁻¹ ^ k) = β⁻¹ ^ k * (1 - β⁻¹) := by ring
    rw [hnum]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hinv : 1 < β⁻¹ := one_lt_inv_iff₀.mpr ⟨hβ, hlt⟩
      have hpow : 1 < β⁻¹ ^ N := one_lt_pow₀ hinv (by omega)
      apply div_pos_of_neg_of_neg
      · exact mul_neg_of_pos_of_neg (pow_pos hβ' k) (by linarith)
      · linarith
    · have hinv : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hpow : β⁻¹ ^ N < 1 := pow_lt_one₀ hβ'.le hinv (by omega)
      apply div_pos
      · exact mul_pos (pow_pos hβ' k) (by linarith)
      · linarith

-- The increments of the fixation probability of the birth-death chain grow by the factor `β`.
private theorem moranFixation_sub_pred (hβ : 0 < β) {N k : ℕ} (hk : 0 < k) :
    moranFixation β N k - moranFixation β N (k - 1) =
      β * (moranFixation β N (k + 1) - moranFixation β N k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold moranFixation
  split_ifs with h1
  · subst h1
    push_cast
    ring
  · rw [← sub_div, ← sub_div, ← mul_div_assoc]
    congr 1
    have hb : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ.ne'
    linear_combination (-(β⁻¹ ^ m) * (1 - β⁻¹)) * hb

end MoranFixation

/-! ### Comparison with the birth-death chain -/

section Comparison

variable {r : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}

-- The one-step average of `g(|S|)` minus `g(|S|)`, for `g` the fixation probability of the
-- birth-death chain with forward bias `β`.
private theorem drift_moranFixation (hr : 0 < r) (hW : ∀ i j, 0 ≤ W i j) {β : ℝ} (hβ : 0 < β)
    {S : Finset (Fin N)} (hS0 : S ≠ ∅) {i₀ j₀ : Fin N} (hij : 0 < W i₀ j₀) :
    ∑ i, ∑ j, fitness r S i * W i j / edgeTotal r W S * moranFixation β N #(replace S i j) -
        moranFixation β N #S =
      (moranFixation β N (#S + 1) - moranFixation β N #S) / edgeTotal r W S *
        (r * outWeight W S - β * inWeight W S) := by
  have hE := edgeTotal_pos (S := S) hr hW hij
  have hs := sum_edge_weights (S := S) hr hW hij
  have hk : 0 < #S := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
  have h1 : ∑ i, ∑ j, fitness r S i * W i j / edgeTotal r W S * moranFixation β N #(replace S i j) -
      moranFixation β N #S = (∑ i, ∑ j, fitness r S i * W i j *
        (moranFixation β N #(replace S i j) - moranFixation β N #S)) / edgeTotal r W S := by
    have e : ∑ i, ∑ j, fitness r S i * W i j * (moranFixation β N #(replace S i j) -
        moranFixation β N #S) = ∑ i, ∑ j, fitness r S i * W i j *
          moranFixation β N #(replace S i j) - edgeTotal r W S * moranFixation β N #S := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      rfl
    rw [e, sub_div, mul_div_cancel_left₀ _ hE.ne']
    congr 1
    rw [sum_div]
    exact sum_congr rfl fun i _ => by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring
  rw [h1, sum_mul_sub_card]
  have h2 : moranFixation β N (#S - 1) - moranFixation β N #S =
      -(β * (moranFixation β N (#S + 1) - moranFixation β N #S)) := by
    rw [← moranFixation_sub_pred hβ hk]
    ring
  rw [h2]
  field_simp
  ring

-- If `β w_I(S) ≤ r w_O(S)` for every set other than `∅` and `V`, the fixation probability of the
-- birth-death chain with forward bias `β` lies below the fixation probability.
theorem moranFixation_card_le (hr : 0 < r) (hW : ∀ i j, 0 ≤ W i j) (hout : HasOutEdges W)
    {β : ℝ} (hβ : 0 < β)
    (hcmp : ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ → β * inWeight W S ≤ r * outWeight W S)
    {φ : Finset (Fin N) → ℝ} (hφ : IsEdgeFixationFunction r W φ) (S : Finset (Fin N)) :
    moranFixation β N #S ≤ φ S := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : S = ∅ := Subsingleton.elim _ _
    subst this
    simp [moranFixation_zero, hφ.1]
  have key := nonpos_of_sub (d := fun T => moranFixation β N #T - φ T) hr hW hout
    (by simp [moranFixation_zero, hφ.1]) (by simp [moranFixation_self hβ hN.ne', hφ.2.1])
    (fun T hT0 hTU => ?_) S
  · linarith
  · obtain ⟨i, hi, j, hj, hij⟩ := hout T hT0 hTU
    have hd := drift_moranFixation hr hW hβ hT0 hij
    have hE := edgeTotal_pos (S := T) hr hW hij
    have hpos : 0 < moranFixation β N (#T + 1) - moranFixation β N #T :=
      moranFixation_succ_sub_pos hβ ((card_lt_iff_ne_univ T).mpr hTU |>.trans_eq
        (by simp))
    have hnn : 0 ≤ (moranFixation β N (#T + 1) - moranFixation β N #T) / edgeTotal r W T *
        (r * outWeight W T - β * inWeight W T) :=
      mul_nonneg (div_nonneg hpos.le hE.le) (by linarith [hcmp T hT0 hTU])
    have hsplit : ∑ a, ∑ b, fitness r T a * W a b / edgeTotal r W T *
        (moranFixation β N #(replace T a b) - φ (replace T a b)) =
        ∑ a, ∑ b, fitness r T a * W a b / edgeTotal r W T * moranFixation β N #(replace T a b) -
          ∑ a, ∑ b, fitness r T a * W a b / edgeTotal r W T * φ (replace T a b) := by
      simp_rw [mul_sub, sum_sub_distrib]
    change moranFixation β N #T - φ T ≤ _
    rw [hsplit, ← hφ.2.2 T hT0 hTU]
    linarith

-- If `r w_O(S) ≤ β w_I(S)` for every set other than `∅` and `V`, the fixation probability lies
-- below that of the birth-death chain with forward bias `β`.
theorem le_moranFixation_card (hr : 0 < r) (hW : ∀ i j, 0 ≤ W i j) (hout : HasOutEdges W)
    {β : ℝ} (hβ : 0 < β)
    (hcmp : ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ → r * outWeight W S ≤ β * inWeight W S)
    {φ : Finset (Fin N) → ℝ} (hφ : IsEdgeFixationFunction r W φ) (S : Finset (Fin N)) :
    φ S ≤ moranFixation β N #S := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : S = ∅ := Subsingleton.elim _ _
    subst this
    simp [moranFixation_zero, hφ.1]
  have key := nonpos_of_sub (d := fun T => φ T - moranFixation β N #T) hr hW hout
    (by simp [moranFixation_zero, hφ.1]) (by simp [moranFixation_self hβ hN.ne', hφ.2.1])
    (fun T hT0 hTU => ?_) S
  · linarith
  · obtain ⟨i, hi, j, hj, hij⟩ := hout T hT0 hTU
    have hd := drift_moranFixation hr hW hβ hT0 hij
    have hE := edgeTotal_pos (S := T) hr hW hij
    have hpos : 0 < moranFixation β N (#T + 1) - moranFixation β N #T :=
      moranFixation_succ_sub_pos hβ ((card_lt_iff_ne_univ T).mpr hTU |>.trans_eq
        (by simp))
    have hnp : (moranFixation β N (#T + 1) - moranFixation β N #T) / edgeTotal r W T *
        (r * outWeight W T - β * inWeight W T) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hpos.le hE.le)
        (by linarith [hcmp T hT0 hTU])
    have hsplit : ∑ a, ∑ b, fitness r T a * W a b / edgeTotal r W T *
        (φ (replace T a b) - moranFixation β N #(replace T a b)) =
        ∑ a, ∑ b, fitness r T a * W a b / edgeTotal r W T * φ (replace T a b) -
          ∑ a, ∑ b, fitness r T a * W a b / edgeTotal r W T *
            moranFixation β N #(replace T a b) := by
      simp_rw [mul_sub, sum_sub_distrib]
    change φ T - moranFixation β N #T ≤ _
    rw [hsplit, ← hφ.2.2 T hT0 hTU]
    linarith

end Comparison

/-! ### The fixation probability of a single mutant in a well-mixed population -/

section Lipschitz

-- `∑_{j < N} j y^j ≤ (∑_{j < N} y^j)²` for `y ≥ 0`.
private theorem sum_mul_pow_le_sq {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    ∑ j ∈ range N, (j : ℝ) * y ^ j ≤ (∑ j ∈ range N, y ^ j) ^ 2 := by
  have h1 : ∑ j ∈ range N, (j : ℝ) * y ^ j = ∑ j ∈ range N, ∑ _a ∈ range j, y ^ j := by
    refine sum_congr rfl fun j _ => ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have h2 : ∑ j ∈ range N, ∑ _a ∈ range j, y ^ j = ∑ a ∈ range N, ∑ j ∈ Ioo a N, y ^ j := by
    apply sum_comm'
    intro j a
    simp only [mem_range, mem_Ioo]
    omega
  have h3 : ∀ a ∈ range N, ∑ j ∈ Ioo a N, y ^ j ≤ y ^ a * ∑ k ∈ range N, y ^ k := by
    intro a _
    calc ∑ j ∈ Ioo a N, y ^ j ≤ ∑ j ∈ Ico a (a + N), y ^ j :=
          sum_le_sum_of_subset_of_nonneg (fun j hj => by
            simp only [mem_Ioo, mem_Ico] at hj ⊢
            omega) (fun j _ _ => pow_nonneg hy j)
      _ = ∑ k ∈ range N, y ^ (a + k) := by
          rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      _ = y ^ a * ∑ k ∈ range N, y ^ k := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => pow_add y a k
  rw [h1, h2, sq, sum_mul]
  exact sum_le_sum h3

-- The single-mutant fixation probability as a function of `t = log r`.
private theorem hasDerivAt_inv_sum_exp (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (∑ j ∈ range N, Real.exp (-(j * t)))⁻¹)
      ((∑ j ∈ range N, (j : ℝ) * Real.exp (-(j * t))) /
        (∑ j ∈ range N, Real.exp (-(j * t))) ^ 2) t := by
  have hA0 := HasDerivAt.sum (u := range N) (A := fun (j : ℕ) (t : ℝ) => Real.exp (-(j * t)))
    (A' := fun j => Real.exp (-(j * t)) * (-(j : ℝ))) (x := t) fun j _ => by
      have := (((hasDerivAt_id t).const_mul (j : ℝ)).neg).exp
      simpa using this
  have hA : HasDerivAt (fun t : ℝ => ∑ j ∈ range N, Real.exp (-(j * t)))
      (-∑ j ∈ range N, (j : ℝ) * Real.exp (-(j * t))) t := by
    have e : ∑ j ∈ range N, Real.exp (-(j * t)) * (-(j : ℝ)) =
        -∑ j ∈ range N, (j : ℝ) * Real.exp (-(j * t)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [← e]
    convert hA0 using 1
    ext s
    simp [Finset.sum_apply]
  have hpos : 0 < ∑ j ∈ range N, Real.exp (-(j * t)) :=
    sum_pos (fun j _ => Real.exp_pos _) (nonempty_range_iff.mpr (by omega))
  convert hA.inv hpos.ne' using 1
  ring

-- For `x > 0`: `ρ_N(x) = 1 / ∑_{j < N} x^{-j}`.
private theorem moranFixation_one_eq {x : ℝ} (hx : 0 < x) :
    moranFixation x N 1 = (∑ j ∈ range N, Real.exp (-(j * Real.log x)))⁻¹ := by
  have he : ∀ j : ℕ, Real.exp (-(j * Real.log x)) = x⁻¹ ^ j := fun j => by
    rw [← Real.exp_log (inv_pos.mpr hx), ← Real.exp_nat_mul, Real.log_inv]
    ring_nf
  simp_rw [he]
  unfold moranFixation
  split_ifs with h1
  · subst h1
    simp
  · have hy : x⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.mp h)
    rw [geom_sum_eq hy, inv_div, pow_one]
    rw [← neg_sub x⁻¹ 1, ← neg_sub (x⁻¹ ^ N) 1, neg_div_neg_eq]

/-- **The well-mixed fixation probability is `1`-Lipschitz in `log r`.** For `N ≥ 1` and
`0 < α ≤ β`, the fixation probability `ρ_N(r) = (1 - r⁻¹) / (1 - r⁻ᴺ)` of a single mutant of
fitness `r` in a well-mixed population of `N` individuals (`moranFixation r N 1`, which is `1 / N`
at `r = 1`) satisfies `ρ_N(β) - ρ_N(α) ≤ log (β / α)`.

Source: derived here, as the integrated form of the bound `ρ_N'(r) ≤ 1 / r` for `r > 0` of
B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, eq. (1.33) (the version read: the
Supplementary Information file of the published article). -/
theorem moranFixation_one_sub_le_log (hN : 1 ≤ N) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    moranFixation β N 1 - moranFixation α N 1 ≤ Real.log (β / α) := by
  set h : ℝ → ℝ := fun t => (∑ j ∈ range N, Real.exp (-(j * t)))⁻¹ with hh
  have hderiv : ∀ t, HasDerivAt (fun t => h t - t)
      ((∑ j ∈ range N, (j : ℝ) * Real.exp (-(j * t))) /
        (∑ j ∈ range N, Real.exp (-(j * t))) ^ 2 - 1) t := fun t =>
    (hasDerivAt_inv_sum_exp N hN t).sub (hasDerivAt_id t)
  have hanti : Antitone (fun t => h t - t) := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hderiv t).differentiableAt
    · intro t
      rw [(hderiv t).deriv]
      have hpos : 0 < ∑ j ∈ range N, Real.exp (-(j * t)) :=
        sum_pos (fun j _ => Real.exp_pos _) (nonempty_range_iff.mpr (by omega))
      have hy : ∀ j : ℕ, Real.exp (-(j * t)) = Real.exp (-t) ^ j := fun j => by
        rw [← Real.exp_nat_mul]
        ring_nf
      have hle : ∑ j ∈ range N, (j : ℝ) * Real.exp (-(j * t)) ≤
          (∑ j ∈ range N, Real.exp (-(j * t))) ^ 2 := by
        simp_rw [hy]
        exact sum_mul_pow_le_sq (Real.exp_pos _).le N
      have : (∑ j ∈ range N, (j : ℝ) * Real.exp (-(j * t))) /
          (∑ j ∈ range N, Real.exp (-(j * t))) ^ 2 ≤ 1 :=
        (div_le_one (pow_pos hpos 2)).mpr hle
      linarith
  have hβ : 0 < β := hα.trans_le hαβ
  have key := hanti (Real.log_le_log hα hαβ)
  simp only [hh] at key
  rw [moranFixation_one_eq hβ, moranFixation_one_eq hα, Real.log_div hβ.ne' hα.ne']
  linarith

end Lipschitz

/-! ### The robust isothermal theorem -/

section Robust

variable {W : Matrix (Fin N) (Fin N) ℝ}

-- A positive weight of the edges leaving `S` gives an edge leaving `S`.
private theorem exists_of_outWeight_pos {S : Finset (Fin N)} (h : 0 < outWeight W S) :
    ∃ i ∈ S, ∃ j ∉ S, 0 < W i j := by
  by_contra hc
  push Not at hc
  have : outWeight W S ≤ 0 :=
    sum_nonpos fun i hi => sum_nonpos fun j hj => hc i hi j (mem_compl.mp hj)
  linarith

-- The hypothesis of the robust isothermal theorem forces positive weights across every cut, and
-- bounds the ratio of the weights between `1 / (1 + ε)` and `1 + ε`.
private theorem ratio_bounds (hW : ∀ i j, 0 ≤ W i j) {ε : ℝ} (hε1 : ε < 1)
    (hratio : ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ → |outWeight W S / inWeight W S - 1| ≤ ε)
    {S : Finset (Fin N)} (hS0 : S ≠ ∅) (hSU : S ≠ univ) :
    0 < inWeight W S ∧ 0 < outWeight W S ∧ outWeight W S ≤ (1 + ε) * inWeight W S ∧
      inWeight W S ≤ (1 + ε) * outWeight W S := by
  have hpos : ∀ T : Finset (Fin N), T ≠ ∅ → T ≠ univ → 0 < inWeight W T := by
    intro T hT0 hTU
    have hnn : 0 ≤ inWeight W T := sum_nonneg fun i _ => sum_nonneg fun j _ => hW i j
    rcases hnn.lt_or_eq with h | h
    · exact h
    · have := hratio T hT0 hTU
      rw [← h, div_zero, zero_sub, abs_neg, abs_one] at this
      linarith
  have hc0 : Sᶜ ≠ ∅ := fun h => hSU (by simpa using congrArg compl h)
  have hcU : Sᶜ ≠ univ := fun h => hS0 (by simpa using congrArg compl h)
  have hI := hpos S hS0 hSU
  have hO : 0 < outWeight W S := by
    rw [outWeight_eq_inWeight_compl]
    exact hpos Sᶜ hc0 hcU
  refine ⟨hI, hO, ?_, ?_⟩
  · have h1 := (abs_le.mp (hratio S hS0 hSU)).2
    rw [sub_le_iff_le_add, div_le_iff₀ hI] at h1
    linarith
  · have h2 := (abs_le.mp (hratio Sᶜ hc0 hcU)).2
    have hout : outWeight W Sᶜ = inWeight W S := by
      rw [outWeight_eq_inWeight_compl, compl_compl]
    have hin : inWeight W Sᶜ = outWeight W S := (outWeight_eq_inWeight_compl W S).symm
    rw [hout, hin, sub_le_iff_le_add, div_le_iff₀ hO] at h2
    linarith

/-- **Robust isothermal theorem, edge sampling.** Let `N ≥ 1`, let `W` be a real `N × N` matrix
with nonnegative entries, let `0 ≤ ε < 1`, and suppose that every set `S` of vertices other than
`∅` and `V` satisfies `|w_O(S) / w_I(S) - 1| ≤ ε`, where `w_O(S)` and `w_I(S)` are the weights of
the edges leaving and entering `S` (`outWeight`, `inWeight`) and `x / 0` is read as `0`. Then for
every `r > 0` the absorption equations of the Moran process with edge sampling
(`IsEdgeFixationFunction r W`) have a solution, and every solution `φ` satisfies
`|φ {v} - ρ_N(r)| ≤ ε` for every vertex `v` and `|(1 / N) ∑_v φ {v} - ρ_N(r)| ≤ ε`, where
`ρ_N(r) = (1 - r⁻¹) / (1 - r⁻ᴺ)`, with `ρ_N(1) = 1 / N`, is the fixation probability of a single
mutant in a well-mixed population (`moranFixation r N 1`).

Source's version: Adlam and Nowak state, for a connected weighted directed graph and the process
in which an edge `(i, j)` is chosen with probability proportional to its weight and to the fitness
of `i`, that `sup_{r > 0} |ρ_M(r) - ρ_G(r)| ≤ ε` for a mutant placed at a uniformly random vertex
(Theorem 3.1, proved as Theorem 1.2), and at the end of Section 1 they remark that the bound of
Theorem 1.2 holds for a mutant started at any vertex. The existence of a solution is derived
here.

Source: B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, Section 3, Theorem 3.1 (the
version read: the Supplementary Information file of the published article). -/
theorem robust_isothermal_theorem_edge (hN : 0 < N) (hW : ∀ i j, 0 ≤ W i j) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hratio : ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ → |outWeight W S / inWeight W S - 1| ≤ ε)
    {r : ℝ} (hr : 0 < r) :
    (∃ φ, IsEdgeFixationFunction r W φ) ∧ ∀ φ, IsEdgeFixationFunction r W φ →
      (∀ v, |φ {v} - moranFixation r N 1| ≤ ε) ∧
        |(∑ v, φ {v}) / N - moranFixation r N 1| ≤ ε := by
  have hout : HasOutEdges W := fun S hS0 hSU =>
    exists_of_outWeight_pos (ratio_bounds hW hε1 hratio hS0 hSU).2.1
  refine ⟨exists_isEdgeFixationFunction hN hr hW hout, fun φ hφ => ?_⟩
  have h1ε : 0 < 1 + ε := by linarith
  have hlow : ∀ v, moranFixation (r / (1 + ε)) N 1 ≤ φ {v} := fun v => by
    have := moranFixation_card_le hr hW hout (div_pos hr h1ε) (fun S hS0 hSU => by
      obtain ⟨hI, hO, -, h2⟩ := ratio_bounds hW hε1 hratio hS0 hSU
      rw [div_mul_eq_mul_div, div_le_iff₀ h1ε]
      nlinarith) hφ {v}
    rwa [card_singleton] at this
  have hup : ∀ v, φ {v} ≤ moranFixation (r * (1 + ε)) N 1 := fun v => by
    have := le_moranFixation_card hr hW hout (mul_pos hr h1ε) (fun S hS0 hSU => by
      obtain ⟨hI, hO, h1, -⟩ := ratio_bounds hW hε1 hratio hS0 hSU
      nlinarith) hφ {v}
    rwa [card_singleton] at this
  have hlog : Real.log (1 + ε) ≤ ε := by
    have := Real.log_le_sub_one_of_pos h1ε
    linarith
  have hA : moranFixation r N 1 - moranFixation (r / (1 + ε)) N 1 ≤ ε := by
    have := moranFixation_one_sub_le_log hN (div_pos hr h1ε)
      (div_le_self hr.le (by linarith : (1 : ℝ) ≤ 1 + ε))
    have e : r / (r / (1 + ε)) = 1 + ε := by field_simp
    rw [e] at this
    linarith
  have hB : moranFixation (r * (1 + ε)) N 1 - moranFixation r N 1 ≤ ε := by
    have := moranFixation_one_sub_le_log hN hr
      (le_mul_of_one_le_right hr.le (by linarith : (1 : ℝ) ≤ 1 + ε))
    have e : r * (1 + ε) / r = 1 + ε := by field_simp
    rw [e] at this
    linarith
  have hv : ∀ v, |φ {v} - moranFixation r N 1| ≤ ε := fun v =>
    abs_le.mpr ⟨by linarith [hlow v], by linarith [hup v]⟩
  refine ⟨hv, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hrw : (∑ v, φ {v}) / N - moranFixation r N 1 =
      (∑ v : Fin N, (φ {v} - moranFixation r N 1)) / N := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hrw, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |∑ v : Fin N, (φ {v} - moranFixation r N 1)|
      ≤ ∑ v : Fin N, |φ {v} - moranFixation r N 1| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin N, ε := sum_le_sum fun v _ => hv v
    _ = ε * N := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Robust isothermal theorem.** Let `N ≥ 1`, let `W` be a real `N × N` matrix with nonnegative
entries and every row sum `1`, let `0 ≤ ε < 1`, and suppose that every set `S` of vertices other
than `∅` and `V` satisfies `|w_O(S) / w_I(S) - 1| ≤ ε`, where `w_O(S)` and `w_I(S)` are the weights
of the edges leaving and entering `S` (`outWeight`, `inWeight`) and `x / 0` is read as `0`. Then for
every `r > 0` the absorption equations of the Moran process on `W` with mutant fitness `r`
(`IsFixationFunction r W`) have a solution, and every solution `φ` satisfies `|φ {v} - ρ_N(r)| ≤ ε`
for every vertex `v` and `|(1 / N) ∑_v φ {v} - ρ_N(r)| ≤ ε`, where `ρ_N(r) = (1 - r⁻¹) / (1 - r⁻ᴺ)`,
with `ρ_N(1) = 1 / N`, is the fixation probability of a single mutant in a well-mixed population
(`moranFixation r N 1`).

Source's version: Adlam and Nowak state, for a connected weighted directed graph with stochastic
`W`, that `sup_{r > 0} |ρ_M(r) - ρ_G(r)| ≤ ε` for a mutant placed at a uniformly random vertex
(Theorem 1.2), and at the end of Section 1 they remark that the bound holds for a mutant started at
any vertex. The existence of a solution is derived here.

Source: B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
populations", Sci. Rep. 4 (2014) 6692, main text (the robust isothermal theorem) and Supplementary
Information, Section 1, Theorem 1.2 (the version read: the published article and its
Supplementary Information file). -/
theorem robust_isothermal_theorem (hN : 0 < N) (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hratio : ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ → |outWeight W S / inWeight W S - 1| ≤ ε)
    {r : ℝ} (hr : 0 < r) :
    (∃ φ, IsFixationFunction r W φ) ∧ ∀ φ, IsFixationFunction r W φ →
      (∀ v, |φ {v} - moranFixation r N 1| ≤ ε) ∧
        |(∑ v, φ {v}) / N - moranFixation r N 1| ≤ ε := by
  obtain ⟨⟨φ, hφ⟩, h⟩ := robust_isothermal_theorem_edge hN hW hε0 hε1 hratio hr
  exact ⟨⟨φ, (isEdgeFixationFunction_iff hrow φ).mp hφ⟩, fun ψ hψ =>
    h ψ ((isEdgeFixationFunction_iff hrow ψ).mpr hψ)⟩

-- An irreducible matrix with nonnegative entries has an edge leaving every set other than `∅`
-- and `V`.
theorem hasOutEdges_of_irreducible (hW : ∀ i j, 0 ≤ W i j)
    (hirr : ∀ i j, ∃ k : ℕ, 0 < (W ^ k) i j) : HasOutEdges W := by
  classical
  intro S hS0 hSU
  by_contra hc
  push Not at hc
  have hz : ∀ i ∈ S, ∀ j ∉ S, W i j = 0 := fun i hi j hj => le_antisymm (hc i hi j hj) (hW i j)
  have hp : ∀ k : ℕ, ∀ i ∈ S, ∀ j ∉ S, (W ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi j hj
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hij]
    | succ k ih =>
      intro i hi j hj
      rw [pow_succ, Matrix.mul_apply]
      refine sum_eq_zero fun a _ => ?_
      by_cases ha : a ∈ S
      · rw [hz a ha j hj, mul_zero]
      · rw [ih i hi a ha, zero_mul]
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hS0
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra hall
    push Not at hall
    exact hSU (eq_univ_of_forall hall)
  obtain ⟨k, hk⟩ := hirr i j
  rw [hp k i hi j hj] at hk
  exact lt_irrefl _ hk

-- With every row and column sum `1`, the weights leaving and entering a set agree.
theorem outWeight_eq_inWeight (hrow : ∀ i, ∑ j, W i j = 1) (hcol : ∀ j, ∑ i, W i j = 1)
    (S : Finset (Fin N)) : outWeight W S = inWeight W S := by
  have h1 : outWeight W S = #S - ∑ i ∈ S, ∑ j ∈ S, W i j := by
    unfold outWeight
    have : ∀ i, ∑ j ∈ Sᶜ, W i j = 1 - ∑ j ∈ S, W i j := fun i => by
      rw [← hrow i, ← sum_add_sum_compl S (fun j => W i j)]
      ring
    simp_rw [this, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have h2 : inWeight W S = #S - ∑ i ∈ S, ∑ j ∈ S, W i j := by
    unfold inWeight
    rw [Finset.sum_comm (s := Sᶜ) (t := S) (f := fun i j => W i j)]
    have : ∀ j, ∑ i ∈ Sᶜ, W i j = 1 - ∑ i ∈ S, W i j := fun j => by
      rw [← hcol j, ← sum_add_sum_compl S (fun i => W i j)]
      ring
    simp_rw [this, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm (s := S) (t := S) (f := fun i j => W j i)]
  rw [h1, h2]

/-- **Isothermal theorem.** Let `N ≥ 1` and let `W` be a real `N × N` matrix with nonnegative
entries, every row sum `1` and every column sum `1` (doubly stochastic), that is irreducible (for
all `i, j` some power `W^k` has `(W^k)_{ij} > 0`). Then for every `r > 0` the absorption equations
of the Moran process on `W` with mutant fitness `r` (`IsFixationFunction r W`) have a solution, and
every solution `φ` satisfies `φ(S) = ρ_N(r, |S|)` for every set `S` of vertices, where
`ρ_N(r, k) = (1 - r⁻ᵏ) / (1 - r⁻ᴺ)`, with `ρ_N(1, k) = k / N`, is the fixation probability from `k`
mutants in a well-mixed population (`moranFixation r N k`); in particular `(1 / N) ∑_v φ {v}` is
`ρ_N(r, 1)`, for every `r > 0` including `r = 1`.

Source's version: Adlam and Nowak state, after Lieberman, Hauert and Nowak, that on an isothermal
graph, one whose `W` is doubly stochastic, the fixation probability of a randomly placed mutant of
fitness `r` is `ρ_N(r, 1)` (Theorem 1.1). The irreducibility hypothesis, the statement for every
set `S` and the existence of a solution are derived here.

Source: B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured
populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, Section 1, Theorem 1.1 (the
version read: the Supplementary Information file of the published article); E. Lieberman,
C. Hauert and M. A. Nowak, "Evolutionary dynamics on graphs", Nature 433 (2005) 312–316, p. 313.
-/
theorem isothermal_theorem (hN : 0 < N) (hW : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, ∑ j, W i j = 1)
    (hcol : ∀ j, ∑ i, W i j = 1) (hirr : ∀ i j, ∃ k : ℕ, 0 < (W ^ k) i j) {r : ℝ} (hr : 0 < r) :
    (∃ φ, IsFixationFunction r W φ) ∧ ∀ φ, IsFixationFunction r W φ →
      (∀ S, φ S = moranFixation r N #S) ∧ (∑ v, φ {v}) / N = moranFixation r N 1 := by
  have hout := hasOutEdges_of_irreducible hW hirr
  have heq := outWeight_eq_inWeight hrow hcol
  obtain ⟨φ₀, hφ₀⟩ := exists_isEdgeFixationFunction hN hr hW hout
  refine ⟨⟨φ₀, (isEdgeFixationFunction_iff hrow φ₀).mp hφ₀⟩, fun φ hφ => ?_⟩
  have hφ' := (isEdgeFixationFunction_iff hrow φ).mpr hφ
  have hall : ∀ S, φ S = moranFixation r N #S := fun S =>
    le_antisymm (le_moranFixation_card hr hW hout hr (fun T _ _ => by rw [heq T]) hφ' S)
      (moranFixation_card_le hr hW hout hr (fun T _ _ => by rw [heq T]) hφ' S)
  refine ⟨hall, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [hall, card_singleton, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Robust

end Domains.Biology.Ecology.RobustIsothermalTheorem
