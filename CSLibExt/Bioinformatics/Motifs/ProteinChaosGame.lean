/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.ChaosGameBalls
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Three-dimensional chaos game representation of proteins

Sun, Pei, He and Yau place the twenty amino acids at the vertices of a regular dodecahedron
inscribed in the unit ball `B` centred at `X₀ = (1, 1, 1)` (`vertex`, their Table 1 in exact
form) and map a protein `ω₁ ⋯ ω_N` to the chaos game points `X₀` and
`X_n = (1 - u) ω_n + u X_{n-1}` (`cgrPoint`, their Equation (1)), with the contraction parameter
`u = (√5 - 1) / (√5 + 2√3 - 1)`. The ball controlled by an amino acid `ω` (`aminoBall`, their
Definition 1) has centre `u X₀ + (1 - u) ω` and radius `u`; the ball controlled by a dipeptide
`ω₁ω₂` (`dipeptideBall`, their Definition 2) has centre `u (1 - u) (ω₁ - X₀) + (u X₀ + (1 - u) ω₂)`
and radius `u²`.

`protein_chaos_game_representation` states their Theorem 1, with its part (7) strengthened to
proteins of any lengths and to the recovery of `n` as well as of the prefix, and with disjoint
interiors in place of disjoint balls, together with the metric facts about the dodecahedron that it
uses: every vertex lies on the
boundary of `B`, distinct vertices are at least the edge length `a = 4 / (√3 (1 + √5))` apart, each
vertex is at distance `a` from exactly three others, and `u = a / (2 + a)`. The proofs instantiate
the controlled balls of the chaos game (`ChaosGameBalls`) with `t = u`, `r = 1` and `c = X₀`.

Reference: Z. Sun, S. Pei, R. L. He and S. S.-T. Yau, *A novel numerical representation for
proteins: three-dimensional chaos game representation and its extended natural vector*,
Computational and Structural Biotechnology Journal 18 (2020), 1904–1913, Equation (1), Table 1,
Definitions 1–2 and Theorem 1.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.ProteinChaosGame

open Metric Cslib.Bioinformatics.Motifs.ChaosGameRepresentation

-- The twenty amino acids, by their one-letter codes.
inductive AminoAcid
  | A | R | N | D | C | Q | E | G | H | I | L | K | M | F | P | S | T | W | Y | V
  deriving DecidableEq

namespace AminoAcid

instance : Fintype AminoAcid where
  elems := {A, R, N, D, C, Q, E, G, H, I, L, K, M, F, P, S, T, W, Y, V}
  complete x := by cases x <;> simp

end AminoAcid

open AminoAcid

-- The centre `X₀ = (1, 1, 1)` of the unit ball `B`.
noncomputable def center : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]

-- The contraction parameter `u`.
noncomputable def contraction : ℝ := (√5 - 1) / (√5 + 2 * √3 - 1)

-- The edge length `a` of the dodecahedron.
noncomputable def edgeLength : ℝ := 4 / (√3 * (1 + √5))

-- The vector `√3 (ω - X₀)` for the vertex `ω` of an amino acid, written with `(√5 + 1) / 2 = φ`
-- and `(√5 - 1) / 2 = 1 / φ`.
noncomputable def offset : AminoAcid → EuclideanSpace ℝ (Fin 3)
  | G => !₂[(√5 - 1) / 2, (√5 + 1) / 2, 0]
  | Q => !₂[-((√5 - 1) / 2), (√5 + 1) / 2, 0]
  | P => !₂[(√5 - 1) / 2, -((√5 + 1) / 2), 0]
  | R => !₂[-((√5 - 1) / 2), -((√5 + 1) / 2), 0]
  | I => !₂[(√5 + 1) / 2, 0, (√5 - 1) / 2]
  | H => !₂[-((√5 + 1) / 2), 0, (√5 - 1) / 2]
  | W => !₂[(√5 + 1) / 2, 0, -((√5 - 1) / 2)]
  | T => !₂[-((√5 + 1) / 2), 0, -((√5 - 1) / 2)]
  | F => !₂[0, (√5 - 1) / 2, (√5 + 1) / 2]
  | M => !₂[0, -((√5 - 1) / 2), (√5 + 1) / 2]
  | S => !₂[0, (√5 - 1) / 2, -((√5 + 1) / 2)]
  | D => !₂[0, -((√5 - 1) / 2), -((√5 + 1) / 2)]
  | A => !₂[1, 1, 1]
  | L => !₂[1, -1, 1]
  | C => !₂[1, 1, -1]
  | Y => !₂[-1, 1, 1]
  | K => !₂[-1, -1, 1]
  | N => !₂[-1, 1, -1]
  | E => !₂[-1, -1, -1]
  | V => !₂[1, -1, -1]

/-- **Vertices of the three-dimensional chaos game representation of proteins.** The vertex of an
amino acid $\omega$ is $X_0 + d_\omega / \sqrt3$, where $X_0 = (1, 1, 1)$,
$\varphi = (1 + \sqrt5)/2$ and $d_\omega$ is $(1/\varphi, \varphi, 0)$, $(-1/\varphi, \varphi, 0)$,
$(1/\varphi, -\varphi, 0)$ and $(-1/\varphi, -\varphi, 0)$ for `G`, `Q`, `P` and `R`;
$(\varphi, 0, 1/\varphi)$, $(-\varphi, 0, 1/\varphi)$, $(\varphi, 0, -1/\varphi)$ and
$(-\varphi, 0, -1/\varphi)$ for `I`, `H`, `W` and `T`; $(0, 1/\varphi, \varphi)$,
$(0, -1/\varphi, \varphi)$, $(0, 1/\varphi, -\varphi)$ and $(0, -1/\varphi, -\varphi)$ for `F`, `M`,
`S` and `D`; and $(1, 1, 1)$, $(1, -1, 1)$, $(1, 1, -1)$, $(-1, 1, 1)$, $(-1, -1, 1)$,
$(-1, 1, -1)$, $(-1, -1, -1)$ and $(1, -1, -1)$ for `A`, `L`, `C`, `Y`, `K`, `N`, `E` and `V`.
Rounded to four decimals, these are the coordinates in Table 1 of Sun, Pei, He and Yau (2020).

Source: Z. Sun, S. Pei, R. L. He and S. S.-T. Yau, *A novel numerical representation for
proteins: three-dimensional chaos game representation and its extended natural vector*,
Computational and Structural Biotechnology Journal 18 (2020), 1904–1913, Table 1,
<https://doi.org/10.1016/j.csbj.2020.07.004>. -/
noncomputable def vertex (ω : AminoAcid) : EuclideanSpace ℝ (Fin 3) :=
  center + (√3)⁻¹ • offset ω

/-- **Three-dimensional chaos game representation of a protein.** For a protein
$\omega_1 \cdots \omega_N$, given as `p : Fin N → AminoAcid` with $\omega_{i+1}$ equal to `p i`, the
chaos game points are $X_0 = (1, 1, 1)$ and $X_n = (1 - u)\,\omega_n + u\,X_{n-1}$ for
$1 \le n \le N$, where each amino acid stands for its vertex (`vertex`) and
$u = (\sqrt5 - 1)/(\sqrt5 + 2\sqrt3 - 1)$; `cgrPoint p n` is $X_n$ for $0 \le n \le N$.

Source: Z. Sun, S. Pei, R. L. He and S. S.-T. Yau, *A novel numerical representation for
proteins: three-dimensional chaos game representation and its extended natural vector*,
Computational and Structural Biotechnology Journal 18 (2020), 1904–1913, Eq. (1),
<https://doi.org/10.1016/j.csbj.2020.07.004>. -/
noncomputable def cgrPoint {N : ℕ} (p : Fin N → AminoAcid) (n : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  forwardPointAt vertex contraction center p n (Nat.lt_succ_iff.mp n.isLt)

/-- **Ball controlled by an amino acid in the three-dimensional chaos game representation.** For
an amino acid $\omega$, the closed ball $B_\omega$ with centre $u X_0 + (1 - u)\,\omega$ and radius
$u$, where $X_0 = (1, 1, 1)$, the amino acid stands for its vertex (`vertex`) and
$u = (\sqrt5 - 1)/(\sqrt5 + 2\sqrt3 - 1)$.

Source: Z. Sun, S. Pei, R. L. He and S. S.-T. Yau, *A novel numerical representation for
proteins: three-dimensional chaos game representation and its extended natural vector*,
Computational and Structural Biotechnology Journal 18 (2020), 1904–1913, Definition 1,
<https://doi.org/10.1016/j.csbj.2020.07.004>, which does not say whether the ball is closed. -/
noncomputable def aminoBall (ω : AminoAcid) : Set (EuclideanSpace ℝ (Fin 3)) :=
  closedBall (contraction • center + (1 - contraction) • vertex ω) contraction

/-- **Ball controlled by a dipeptide in the three-dimensional chaos game representation.** For
amino acids $\omega_1$ and $\omega_2$, the closed ball $B_{\omega_1\omega_2}$ with centre
$u(1 - u)(\omega_1 - X_0) + (u X_0 + (1 - u)\,\omega_2)$ and radius $u^2$, where
$X_0 = (1, 1, 1)$, amino acids stand for their vertices (`vertex`) and
$u = (\sqrt5 - 1)/(\sqrt5 + 2\sqrt3 - 1)$.

Source: Z. Sun, S. Pei, R. L. He and S. S.-T. Yau, *A novel numerical representation for
proteins: three-dimensional chaos game representation and its extended natural vector*,
Computational and Structural Biotechnology Journal 18 (2020), 1904–1913, Definition 2,
<https://doi.org/10.1016/j.csbj.2020.07.004>, which does not say whether the ball is closed. -/
noncomputable def dipeptideBall (ω₁ ω₂ : AminoAcid) : Set (EuclideanSpace ℝ (Fin 3)) :=
  closedBall ((contraction * (1 - contraction)) • (vertex ω₁ - center) +
    (contraction • center + (1 - contraction) • vertex ω₂)) (contraction ^ 2)

-- The chaos game points follow the recursion of the definition.
theorem cgrPoint_zero {N : ℕ} (p : Fin N → AminoAcid) : cgrPoint p 0 = center := rfl

theorem cgrPoint_succ {N : ℕ} (p : Fin N → AminoAcid) (i : Fin N) :
    cgrPoint p i.succ =
      (1 - contraction) • vertex (p i) + contraction • cgrPoint p i.castSucc :=
  rfl

/-! ### The dodecahedron -/

private theorem sqrt_five_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem sqrt_three_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem two_lt_sqrt_five : 2 < √5 := by nlinarith [sqrt_five_sq, Real.sqrt_nonneg 5]

private theorem sqrt_five_lt_three : √5 < 3 := by nlinarith [sqrt_five_sq, Real.sqrt_nonneg 5]

private theorem one_lt_sqrt_three : 1 < √3 := by nlinarith [sqrt_three_sq, Real.sqrt_nonneg 3]

private theorem dist_sq_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

private theorem norm_offset (ω : AminoAcid) : ‖offset ω‖ = √3 := by
  have h := dist_sq_eq (offset ω) 0
  rw [dist_zero_right] at h
  rw [← Real.sqrt_sq (norm_nonneg _), h]
  congr 1
  have h5 := sqrt_five_sq
  cases ω <;> simp [offset] <;> nlinarith

-- The three neighbours of each vertex.
private def neighbours : AminoAcid → Finset AminoAcid
  | A => {G, I, F} | L => {P, I, M} | C => {G, W, S} | Y => {Q, H, F}
  | K => {R, H, M} | N => {Q, T, S} | E => {R, T, D} | V => {P, W, D}
  | G => {Q, A, C} | Q => {G, Y, N} | P => {R, L, V} | R => {P, K, E}
  | I => {W, A, L} | H => {T, Y, K} | W => {I, C, V} | T => {H, N, E}
  | F => {M, A, Y} | M => {F, L, K} | S => {D, C, N} | D => {S, E, V}

set_option maxHeartbeats 1000000 in
-- The case split checks all `20 * 20` pairs of vertices, which exceeds the default limit.
private theorem dist_offset_sq (ω ω' : AminoAcid) :
    (ω' ∈ neighbours ω ∧ dist (offset ω) (offset ω') ^ 2 = 6 - 2 * √5) ∨
      (ω' ∉ neighbours ω ∧ (ω = ω' ∨ 4 ≤ dist (offset ω) (offset ω') ^ 2)) := by
  rw [dist_sq_eq]
  have h5 := sqrt_five_sq
  have h2 := two_lt_sqrt_five
  cases ω <;> cases ω' <;> simp [neighbours, offset] <;> nlinarith

private theorem dist_vertex (ω ω' : AminoAcid) :
    dist (vertex ω) (vertex ω') = (√3)⁻¹ * dist (offset ω) (offset ω') := by
  rw [vertex, vertex, dist_add_left, dist_smul₀, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg 3)]

-- Every vertex lies on the unit sphere about `X₀`.
theorem dist_vertex_center (ω : AminoAcid) : dist (vertex ω) center = 1 := by
  rw [vertex, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg 3), norm_offset,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne']

theorem edgeLength_pos : 0 < edgeLength := by
  rw [edgeLength]
  positivity

private theorem edgeLength_sq : edgeLength ^ 2 = (6 - 2 * √5) / 3 := by
  have h5 := sqrt_five_sq
  have h3 := sqrt_three_sq
  rw [edgeLength, div_pow, mul_pow, h3, div_eq_div_iff (by positivity) (by norm_num)]
  nlinarith

private theorem dist_vertex_sq (ω ω' : AminoAcid) :
    dist (vertex ω) (vertex ω') ^ 2 = dist (offset ω) (offset ω') ^ 2 / 3 := by
  rw [dist_vertex, mul_pow, inv_pow, sqrt_three_sq, inv_mul_eq_div]

private theorem dist_vertex_eq_edgeLength_iff (ω ω' : AminoAcid) :
    dist (vertex ω) (vertex ω') = edgeLength ↔ ω' ∈ neighbours ω := by
  rw [← sq_eq_sq₀ dist_nonneg edgeLength_pos.le, dist_vertex_sq, edgeLength_sq]
  have h2 := two_lt_sqrt_five
  have h3 := sqrt_five_lt_three
  rcases dist_offset_sq ω ω' with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · simp only [hn, hd]
  · simp only [hn, iff_false]
    rcases hd with rfl | hd
    · rw [dist_self]
      intro h
      linarith
    · intro h
      linarith

-- Distinct vertices are at least the edge length apart.
theorem edgeLength_le_dist_vertex {ω ω' : AminoAcid} (h : ω ≠ ω') :
    edgeLength ≤ dist (vertex ω) (vertex ω') := by
  have hsq : edgeLength ^ 2 ≤ dist (vertex ω) (vertex ω') ^ 2 := by
    rw [dist_vertex_sq, edgeLength_sq]
    have h2 := two_lt_sqrt_five
    rcases dist_offset_sq ω ω' with ⟨_, hd⟩ | ⟨_, rfl | hd⟩
    · rw [hd]
    · exact absurd rfl h
    · linarith
  nlinarith [edgeLength_pos, dist_nonneg (x := vertex ω) (y := vertex ω')]

open scoped Classical in
-- Each vertex is at the edge length from exactly three vertices.
theorem card_dist_vertex_eq_edgeLength (ω : AminoAcid) :
    (Finset.univ.filter fun ω' => dist (vertex ω) (vertex ω') = edgeLength).card = 3 := by
  have h : (Finset.univ.filter fun ω' => dist (vertex ω) (vertex ω') = edgeLength) =
      neighbours ω := by
    ext ω'
    simp [dist_vertex_eq_edgeLength_iff]
  rw [h]
  cases ω <;> rfl

-- Tangency of the balls of adjacent vertices, `2 u = (1 - u) a`, gives `u = a / (2 + a)`.
theorem contraction_eq : contraction = edgeLength / (2 + edgeLength) := by
  have h5 := sqrt_five_sq
  have h5' := two_lt_sqrt_five
  have h3' := one_lt_sqrt_three
  have hd : 0 < √5 + 2 * √3 - 1 := by linarith
  have ha := edgeLength_pos
  rw [eq_div_iff (by positivity), contraction, edgeLength]
  field_simp
  linear_combination (2 * √3) * h5

theorem contraction_pos : 0 < contraction := by
  have h5' := two_lt_sqrt_five
  have h3' := one_lt_sqrt_three
  rw [contraction]
  apply div_pos <;> linarith

theorem contraction_lt_half : contraction < 2⁻¹ := by
  have h5' := sqrt_five_lt_three
  have h3' := one_lt_sqrt_three
  have h5'' := two_lt_sqrt_five
  rw [contraction, div_lt_iff₀ (by linarith)]
  linarith

theorem one_sub_contraction_mul_edgeLength : (1 - contraction) * edgeLength = 2 * contraction := by
  have ha := edgeLength_pos
  rw [contraction_eq]
  field_simp
  ring

/-! ### Chaos game points and controlled balls -/

private theorem two_mul_contraction_le (ω ω' : AminoAcid) (h : ω ≠ ω') :
    2 * contraction * 1 ≤ (1 - contraction) * dist (vertex ω) (vertex ω') := by
  have h1 : 0 < 1 - contraction := by linarith [contraction_lt_half]
  rw [mul_one, ← one_sub_contraction_mul_edgeLength]
  exact mul_le_mul_of_nonneg_left (edgeLength_le_dist_vertex h) h1.le

private theorem aminoBall_eq (ω : AminoAcid) :
    aminoBall ω =
      closedBall (forwardPoint vertex contraction center ![ω]) (contraction ^ 1 * 1) := by
  rw [aminoBall, forwardPoint_one, pow_one, mul_one, add_comm]

private theorem dipeptideBall_eq (ω₁ ω₂ : AminoAcid) :
    dipeptideBall ω₁ ω₂ =
      closedBall (forwardPoint vertex contraction center ![ω₁, ω₂]) (contraction ^ 2 * 1) := by
  rw [dipeptideBall, forwardPoint_two, mul_one]
  congr 1
  module

private theorem window_one {N : ℕ} (p : Fin N → AminoAcid) (i : ℕ) (h : i + 1 ≤ N) :
    p ∘ Fin.castLE h ∘ Fin.natAdd i = ![p ⟨i, by omega⟩] := by
  funext j
  fin_cases j
  rfl

private theorem window_two {N : ℕ} (p : Fin N → AminoAcid) (i : ℕ) (h : i + 2 ≤ N) :
    p ∘ Fin.castLE h ∘ Fin.natAdd i = ![p ⟨i, by omega⟩, p ⟨i + 1, by omega⟩] := by
  funext j
  fin_cases j <;> rfl

private theorem contraction_le_one : contraction ≤ 1 := by linarith [contraction_lt_half]

private theorem contraction_lt_one : contraction < 1 := by linarith [contraction_lt_half]

theorem aminoBall_inscribed (ω : AminoAcid) :
    aminoBall ω ⊆ closedBall center 1 ∧
      aminoBall ω ∩ frontier (closedBall center 1) = {vertex ω} := by
  rw [frontier_closedBall center one_ne_zero, aminoBall_eq, pow_one]
  exact closedBall_one_inscribed dist_vertex_center contraction_pos contraction_lt_one one_pos ω

theorem dipeptideBall_inscribed (ω₁ ω₂ : AminoAcid) :
    dipeptideBall ω₁ ω₂ ⊆ aminoBall ω₂ ∧ dipeptideBall ω₁ ω₂ ∩ frontier (aminoBall ω₂) =
      {contraction • vertex ω₁ + (1 - contraction) • vertex ω₂} := by
  rw [dipeptideBall_eq, aminoBall_eq, pow_one,
    frontier_closedBall _ (mul_pos contraction_pos one_pos).ne', add_comm (contraction • _)]
  exact closedBall_two_inscribed dist_vertex_center contraction_pos contraction_lt_one one_pos ω₁ ω₂

theorem cgrPoint_mem_aminoBall {N : ℕ} (p : Fin N → AminoAcid) (i : Fin N) :
    cgrPoint p i.succ ∈ aminoBall (p i) := by
  have h := forwardPointAt_mem_ball (fun ω => (dist_vertex_center ω).le) contraction_pos
    contraction_le_one one_pos p i.val 1 i.isLt
  rw [window_one] at h
  rw [aminoBall_eq]
  exact ball_subset_closedBall h

theorem cgrPoint_mem_dipeptideBall {N : ℕ} (p : Fin N → AminoAcid) (i : ℕ) (hi : i + 1 < N) :
    cgrPoint p ⟨i + 2, by omega⟩ ∈ dipeptideBall (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
  have h := forwardPointAt_mem_ball (fun ω => (dist_vertex_center ω).le) contraction_pos
    contraction_le_one one_pos p i 2 hi
  rw [window_two] at h
  rw [dipeptideBall_eq]
  exact ball_subset_closedBall h

theorem disjoint_interior_aminoBall {ω ω' : AminoAcid} (h : ω ≠ ω') :
    Disjoint (interior (aminoBall ω)) (interior (aminoBall ω')) := by
  rw [aminoBall_eq, aminoBall_eq, pow_one]
  exact disjoint_interior_closedBall_one contraction_pos contraction_le_one one_pos
    two_mul_contraction_le h

theorem aminoBall_inter_aminoBall {ω ω' : AminoAcid}
    (h : dist (vertex ω) (vertex ω') = edgeLength) :
    ∃ x, aminoBall ω ∩ aminoBall ω' = {x} := by
  rw [aminoBall_eq, aminoBall_eq, pow_one]
  exact ⟨_, closedBall_one_inter_closedBall_one contraction_le_one
    (by rw [h, one_sub_contraction_mul_edgeLength, mul_one])⟩

open scoped Classical in
theorem card_cgrPoint_mem_aminoBall {N : ℕ} (p : Fin N → AminoAcid) (ω : AminoAcid) :
    (Finset.univ.filter fun n : Fin (N + 1) => cgrPoint p n ∈ aminoBall ω).card =
      (Finset.univ.filter fun i : Fin N => p i = ω).card := by
  rw [aminoBall_eq]
  refine (card_mem_closedBall_eq_card_window dist_vertex_center contraction_pos
    contraction_lt_half one_pos two_mul_contraction_le p ![ω]).trans ?_
  refine Finset.card_bij (fun a _ => ⟨a.val, by omega⟩) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [window_one] at ha
    simpa using congrFun ha 0
  · intro a _ b _ hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [window_one, ← hi]

open scoped Classical in
theorem card_cgrPoint_mem_dipeptideBall {N : ℕ} (p : Fin N → AminoAcid) (σ τ : AminoAcid) :
    (Finset.univ.filter fun n : Fin (N + 1) => cgrPoint p n ∈ dipeptideBall σ τ).card =
      (Finset.univ.filter fun i : Fin (N - 1) =>
        p ⟨i, by omega⟩ = σ ∧ p ⟨i + 1, by omega⟩ = τ).card := by
  rw [dipeptideBall_eq]
  refine (card_mem_closedBall_eq_card_window dist_vertex_center contraction_pos
    contraction_lt_half one_pos two_mul_contraction_le p ![σ, τ]).trans ?_
  refine Finset.card_bij (fun a _ => ⟨a.val, by omega⟩) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [window_two] at ha
    exact ⟨by simpa using congrFun ha 0, by simpa using congrFun ha 1⟩
  · intro a _ b _ hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [window_two, ← hi.1, ← hi.2]

theorem eq_of_cgrPoint_eq {N N' : ℕ} (p : Fin N → AminoAcid) (p' : Fin N' → AminoAcid)
    (n : Fin (N + 1)) (n' : Fin (N' + 1)) (h : cgrPoint p n = cgrPoint p' n') :
    (n : ℕ) = n' ∧ ∀ (i : ℕ) (hi : i < (n : ℕ)) (hi' : i < (n' : ℕ)),
      p ⟨i, by omega⟩ = p' ⟨i, by omega⟩ :=
  eq_of_forwardPoint_eq dist_vertex_center contraction_pos contraction_lt_half one_pos
    two_mul_contraction_le _ _ h

open scoped Classical in
/-- **Balls of the three-dimensional chaos game representation of proteins.** Let amino acids
stand for their vertices (`vertex`), let $X_0 = (1, 1, 1)$, let $B$ be the closed ball of radius
$1$ centred at $X_0$, let $a = 4/(\sqrt3(1 + \sqrt5))$ and
$u = (\sqrt5 - 1)/(\sqrt5 + 2\sqrt3 - 1)$, and let $B_\omega$ and $B_{\omega\omega'}$ be the
closed balls controlled by an amino acid $\omega$ and by a dipeptide $\omega\omega'$ (`aminoBall`,
`dipeptideBall`). A protein
$\omega_1 \cdots \omega_N$ is a map `p : Fin N → AminoAcid` with $\omega_{i+1}$ equal to `p i`, and
$X_0, \dots, X_N$ are its chaos game points (`cgrPoint`).

Every vertex is at distance $1$ from $X_0$, distinct vertices are at distance at least $a$, each
vertex is at distance exactly $a$ from exactly three vertices, and $u = a/(2 + a)$. Moreover:

1. For every amino acid $\omega$, $B_\omega \subseteq B$ and the only point of $B_\omega$ on the
   boundary of $B$ is $\omega$. For all amino acids $\omega$ and $\omega'$,
   $B_{\omega\omega'} \subseteq B_{\omega'}$ and the only point of $B_{\omega\omega'}$ on the
   boundary of $B_{\omega'}$ is $u\,\omega + (1 - u)\,\omega'$.
2. For every protein, $X_n \in B_{\omega_n}$ for $1 \le n \le N$, and
   $X_n \in B_{\omega_{n-1}\omega_n}$ for $2 \le n \le N$.
3. The balls of distinct amino acids have disjoint interiors, and the balls of two amino acids
   whose vertices are at distance $a$ meet in exactly one point.
4. For every protein and all amino acids $\omega$ and $\omega'$, the number of $n$ with
   $0 \le n \le N$ and $X_n \in B_\omega$ equals the number of $i$ with $1 \le i \le N$ and
   $\omega_i = \omega$, and the number of $n$ with $0 \le n \le N$ and $X_n \in B_{\omega\omega'}$
   equals the number of $i$ with $1 \le i < N$, $\omega_i = \omega$ and $\omega_{i+1} = \omega'$.
5. For proteins $\omega_1 \cdots \omega_N$ and $\omega'_1 \cdots \omega'_{N'}$ with chaos game
   points $X_n$ and $X'_m$, if $X_n = X'_m$ then $n = m$ and $\omega_i = \omega'_i$ for
   $1 \le i \le n$: the point $X_n$ determines $n$ and the prefix $\omega_1 \cdots \omega_n$.

Clauses 1, 2 and 4 are parts (1)–(4) and (6) of Theorem 1 of Sun, Pei, He and Yau (2020). Its
part (5) says that the balls of distinct amino acids do not meet and that the balls of adjacent
vertices are tangent; for closed balls, as here, tangent balls meet in one point, so clause 3
states disjoint interiors instead. Its part (7) says that, for one protein and one $n$, the point
$X_n$ determines $\omega_1 \cdots \omega_n$; clause 5 is stronger, as it compares two proteins of
any lengths and also recovers $n$.

Source: Z. Sun, S. Pei, R. L. He and S. S.-T. Yau, *A novel numerical representation for
proteins: three-dimensional chaos game representation and its extended natural vector*,
Computational and Structural Biotechnology Journal 18 (2020), 1904–1913, Theorem 1,
<https://doi.org/10.1016/j.csbj.2020.07.004>. -/
theorem protein_chaos_game_representation :
    ((∀ ω, dist (vertex ω) center = 1) ∧
      (∀ ω ω', ω ≠ ω' → edgeLength ≤ dist (vertex ω) (vertex ω')) ∧
      (∀ ω, (Finset.univ.filter fun ω' => dist (vertex ω) (vertex ω') = edgeLength).card = 3) ∧
      contraction = edgeLength / (2 + edgeLength)) ∧
    ((∀ ω, aminoBall ω ⊆ closedBall center 1 ∧
        aminoBall ω ∩ frontier (closedBall center 1) = {vertex ω}) ∧
      ∀ ω ω', dipeptideBall ω ω' ⊆ aminoBall ω' ∧
        dipeptideBall ω ω' ∩ frontier (aminoBall ω') =
          {contraction • vertex ω + (1 - contraction) • vertex ω'}) ∧
    (∀ (N : ℕ) (p : Fin N → AminoAcid),
      (∀ i : Fin N, cgrPoint p i.succ ∈ aminoBall (p i)) ∧
      ∀ (i : ℕ) (hi : i + 1 < N),
        cgrPoint p ⟨i + 2, by omega⟩ ∈ dipeptideBall (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
    ((∀ ω ω', ω ≠ ω' → Disjoint (interior (aminoBall ω)) (interior (aminoBall ω'))) ∧
      ∀ ω ω', dist (vertex ω) (vertex ω') = edgeLength →
        ∃ x, aminoBall ω ∩ aminoBall ω' = {x}) ∧
    (∀ (N : ℕ) (p : Fin N → AminoAcid),
      (∀ ω, (Finset.univ.filter fun n : Fin (N + 1) => cgrPoint p n ∈ aminoBall ω).card =
        (Finset.univ.filter fun i : Fin N => p i = ω).card) ∧
      ∀ ω ω', (Finset.univ.filter fun n : Fin (N + 1) =>
          cgrPoint p n ∈ dipeptideBall ω ω').card =
        (Finset.univ.filter fun i : Fin (N - 1) =>
          p ⟨i, by omega⟩ = ω ∧ p ⟨i + 1, by omega⟩ = ω').card) ∧
    ∀ (N N' : ℕ) (p : Fin N → AminoAcid) (p' : Fin N' → AminoAcid) (n : Fin (N + 1))
      (n' : Fin (N' + 1)), cgrPoint p n = cgrPoint p' n' →
        (n : ℕ) = n' ∧ ∀ (i : ℕ) (hi : i < (n : ℕ)) (hi' : i < (n' : ℕ)),
          p ⟨i, by omega⟩ = p' ⟨i, by omega⟩ :=
  ⟨⟨dist_vertex_center, fun _ _ => edgeLength_le_dist_vertex, card_dist_vertex_eq_edgeLength,
      contraction_eq⟩,
    ⟨aminoBall_inscribed, dipeptideBall_inscribed⟩,
    fun _ p => ⟨cgrPoint_mem_aminoBall p, cgrPoint_mem_dipeptideBall p⟩,
    ⟨fun _ _ => disjoint_interior_aminoBall, fun _ _ => aminoBall_inter_aminoBall⟩,
    fun _ p => ⟨card_cgrPoint_mem_aminoBall p, card_cgrPoint_mem_dipeptideBall p⟩,
    fun _ _ => eq_of_cgrPoint_eq⟩

end Cslib.Bioinformatics.Motifs.ProteinChaosGame
