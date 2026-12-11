/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Contradiction
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# Razborov's minimum triangle density theorem

For an edge density `a ∈ [0, 1]`, Razborov proved that the asymptotically minimal triangle
density `g₃(a)` of graphs with edge density `a` is at least the function `h(a)`
(`razborovTriangleDensity`) given by complete multipartite graphs, settling the
Lovász-Simonovits form of a question of Erdős (A. A. Razborov, *On the minimal density of
triangles in graphs*, Combin. Probab. Comput. 17 (2008), 603-618).

We follow the elementary proof of Nikiforov (*The number of cliques in graphs of given order and
size*, Trans. Amer. Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305, Theorem 1.2 for `r = 3`).
It proves the exact inequality `h(e) ≤ t` for every vertex-weighted fractional graph with edge
density `e` and triangle density `t` (`razborovTriangleDensity_le_triangleDensity`) by studying
an extremal counterexample with the least number of vertices. Applied to a simple graph with
uniform weights, this gives the finite form `razborov_minimum_triangle_density`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

/-- **Razborov's bound for weighted fractional graphs.** Every vertex-weighted fractional graph
with edge density `e` has triangle density at least `h(e)`. -/
theorem razborovTriangleDensity_le_triangleDensity :
    ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ), IsFractionalGraph A → IsProbVec x →
      razborovTriangleDensity (edgeDensity A x) ≤ triangleDensity A x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A x hA hx
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨B, y, hB⟩ := exists_extremal ih hA hx hlt
    exact hB.false

/-- **Razborov's bound, monotone form.** If a vertex-weighted fractional graph has edge density
at least `a`, its triangle density is at least `h(a)`. -/
theorem razborovTriangleDensity_le_triangleDensity_of_le {n : ℕ} {A : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hA : IsFractionalGraph A) (hx : IsProbVec x) {a : ℝ}
    (ha : a ≤ edgeDensity A x) : razborovTriangleDensity a ≤ triangleDensity A x := by
  have hT := triangleDensity_nonneg hA hx
  rcases le_or_gt a 0 with ha0 | ha0
  · rw [razborovTriangleDensity_of_le_half (by linarith)]
    exact hT
  · have he : 0 < edgeDensity A x := ha0.trans_le ha
    have hα1 : a / edgeDensity A x ≤ 1 := div_le_one_of_le₀ ha he.le
    have hα0 : 0 ≤ a / edgeDensity A x := by positivity
    have key := razborovTriangleDensity_le_triangleDensity n _ x (hA.smul hα0 hα1) hx
    rw [edgeDensity_smul, div_mul_cancel₀ _ he.ne', triangleDensity_smul] at key
    exact key.trans (mul_le_of_le_one_left hT (pow_le_one₀ hα0 hα1))

/-- Razborov's function is continuous from the left at every `a ≤ 1`. -/
theorem razborovTriangleDensity_left_continuous' {a : ℝ} (ha1 : a ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ b, a - δ < b → b ≤ a →
      razborovTriangleDensity a - ε < razborovTriangleDensity b := by
  rcases ha1.lt_or_eq with ha1 | rfl
  · exact razborovTriangleDensity_left_continuous ha1 hε
  · have h1 : razborovTriangleDensity 1 = 1 := by
      unfold razborovTriangleDensity
      norm_num
    set d : ℝ := min (1 / 2) (ε / 3) with hd
    have hd0 : 0 < d := by positivity
    have hd1 : d ≤ 1 / 2 := min_le_left _ _
    have hd2 : d ≤ ε / 3 := min_le_right _ _
    refine ⟨d, hd0, fun b hb hb1 => ?_⟩
    rw [h1]
    rcases hb1.lt_or_eq with hb1 | rfl
    · have hb0 : 0 ≤ b := by linarith
      obtain ⟨s, u, v, hv, hvu, hsum, hed⟩ := exists_profile hb0 hb1
      have hg := edgeDensity_mul_le_triangleDensity isFractionalGraph_completeGraph
        (isProbVec_profile (hv.le.trans hvu) hv.le hsum)
      rw [triangleDensity_profile_eq hv hvu hsum, hed] at hg
      nlinarith [mul_pos (sub_pos.2 hb) (by linarith : (0 : ℝ) < 3 - 4 * d), sq_nonneg d,
        sq_nonneg (b - (1 - d))]
    · rw [h1]
      linarith

/-- **Razborov's minimum triangle density theorem.** For every edge density `a ∈ [0, 1]` and
every `ε > 0` there is `N` such that every simple graph on `n ≥ N` vertices with at least
`a C(n, 2)` edges has at least `(h(a) - ε) C(n, 3)` triangles, where `h` is
`razborovTriangleDensity` (A. A. Razborov, *On the minimal density of triangles in graphs*,
Combin. Probab. Comput. 17 (2008), 603-618; proof after V. Nikiforov, Trans. Amer. Math. Soc.
363 (2011), 1599-1618, arXiv:0710.2305, Theorem 1.2 for `r = 3`). The source's hypothesis
`0 ≤ a` is kept but not needed: for `a < 0`, `h(a) = 0` and the bound is trivial. -/
theorem razborov_minimum_triangle_density (a : ℝ) (_ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      a * (n.choose 2 : ℝ) ≤ (#G.edgeFinset : ℝ) →
        (razborovTriangleDensity a - ε) * (n.choose 3 : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) := by
  obtain ⟨δ, hδ, hcont⟩ := razborovTriangleDensity_left_continuous' ha₁ hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn G _ hE => ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 / δ < n := hN.trans_le hNn
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn1
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hnpos : 0 < n := by exact_mod_cast hn0
  set b : ℝ := a * (1 - 1 / n) with hb
  have hb' : b = a - a / n := by rw [hb]; ring
  have hbδ : a - δ < b := by
    have h1n : 1 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hδ] at hn1
      linarith
    have : a / n ≤ 1 / n := div_le_div_of_nonneg_right ha₁ hn0.le
    linarith
  have hba : b ≤ a := by
    have : 0 ≤ a / n := by positivity
    linarith
  have hE' : b ≤ edgeDensity (adjMatrix G) (fun _ => (n : ℝ)⁻¹) := by
    have hE2 := hE
    rw [Nat.cast_choose_two] at hE2
    rw [edgeDensity_adjMatrix_uniform, le_div_iff₀ (by positivity)]
    have : b * (n : ℝ) ^ 2 = 2 * (a * (n * (n - 1) / 2)) := by
      rw [hb]
      field_simp
    linarith
  have hT := razborovTriangleDensity_le_triangleDensity_of_le (isFractionalGraph_adjMatrix G)
    (isProbVec_uniform hnpos) hE'
  rw [triangleDensity_adjMatrix_uniform] at hT
  have hlt := hcont b hbδ hba
  have hchoose : ((n.choose 3 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
    have := Nat.choose_le_pow_div (α := ℝ) 3 n
    norm_num [Nat.factorial] at this
    exact this
  rcases le_or_gt (razborovTriangleDensity a - ε) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (by positivity)
  · calc (razborovTriangleDensity a - ε) * (n.choose 3 : ℝ)
          ≤ (razborovTriangleDensity a - ε) * ((n : ℝ) ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left hchoose hpos.le
      _ ≤ (6 * (#(G.cliqueFinset 3) : ℝ) / (n : ℝ) ^ 3) * ((n : ℝ) ^ 3 / 6) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (#(G.cliqueFinset 3) : ℝ) := by
            field_simp

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
