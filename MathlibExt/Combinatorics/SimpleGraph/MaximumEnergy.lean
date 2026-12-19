/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Koolen–Moulton maximum graph energy bound

The energy is the orthogonal trace maximum of the adjacency matrix. Comparing a maximizing
orthogonal matrix to the sign matrix $2A-J$ gives two explicit nonnegative defects: one
in Frobenius distance and one on the constant vector. Both must vanish at equality.
-/

namespace SimpleGraph

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev herm := (isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ)))

/-- **Energy of a finite simple graph.** Sum the absolute values of all eigenvalues of its
real symmetric adjacency matrix, counting eigenvalues with multiplicity. This is zero for
the graph on no vertices.

Source: E. R. van Dam, W. H. Haemers and J. H. Koolen, *Regular graphs with maximal energy
per vertex*, [§1, p. 1](https://arxiv.org/pdf/1210.8273#page=1), crediting the definition
to I. Gutman. -/
@[expose] public noncomputable def adjacencyEnergy : ℝ :=
  ∑ i, |(isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i|

private lemma row_sq (Q : orthogonalGroup V ℝ) (i : V) : ∑ j, ((Q : Matrix V V ℝ) i j)^2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff (n := V) (R := ℝ)).mp Q.prop) i) i
  change (∑ j, (Q : Matrix V V ℝ) i j * (Q : Matrix V V ℝ) i j) = (1 : Matrix V V ℝ) i i at h
  simpa [pow_two] using h

private lemma trace_conj (U : unitaryGroup V ℝ) (M : Matrix V V ℝ) :
    (Unitary.conjStarAlgAut ℝ _ U M).trace = M.trace := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

-- Work in an orthonormal eigenbasis of A. Every orthogonal matrix has diagonal
-- entries in [-1,1]; choosing their signs to match the eigenvalues attains the bound.
private lemma orthogonal_trace_max : IsGreatest
    (Set.range (fun Q : orthogonalGroup V ℝ => ((Q : Matrix V V ℝ) * G.adjMatrix ℝ).trace))
    G.adjacencyEnergy := by
  let U := (herm G).eigenvectorUnitary
  let eig := (herm G).eigenvalues
  let C := Unitary.conjStarAlgAut ℝ _ U
  have spec : G.adjMatrix ℝ = C (diagonal eig) := (herm G).spectral_theorem
  let s (i) : ℝ := if 0 ≤ eig i then 1 else -1
  have ds : diagonal s ∈ orthogonalGroup V ℝ := by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst j; by_cases pos : 0 ≤ eig i <;> simp [s, pos]
    · simp [h]
  let D : orthogonalGroup V ℝ := ⟨_, ds⟩
  constructor
  · refine ⟨U * D * star U, ?_⟩
    change (C (diagonal s) * G.adjMatrix ℝ).trace = _
    rw [spec, ← map_mul, trace_conj, diagonal_mul_diagonal, trace_diagonal]
    apply sum_congr rfl; intro i _
    change s i * eig i = |eig i|; by_cases pos : 0 ≤ eig i
    · simp [s, pos, abs_of_nonneg pos]
    · simp [s, pos, abs_of_neg (lt_of_not_ge pos)]
  · rintro _ ⟨Q,rfl⟩
    let T := star U * Q * U
    have eq : C (T : Matrix V V ℝ) = Q := by
      change ((U * (star U * Q * U) * star U : unitaryGroup V ℝ) : Matrix V V ℝ) = Q
      apply congrArg Subtype.val
      simp [Unitary.star_eq_inv, mul_assoc]
    change ((Q : Matrix V V ℝ) * G.adjMatrix ℝ).trace ≤ _
    rw [← eq, spec, ← map_mul, trace_conj]
    change (∑ i, ((T : Matrix V V ℝ) * diagonal eig) i i) ≤ ∑ i, |eig i|
    apply sum_le_sum; intro i _
    have le := single_le_sum (f := fun j => ((T : Matrix V V ℝ) i j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    rw [row_sq] at le
    simp only [mul_diagonal]
    have upper : (T : Matrix V V ℝ) i i ≤ 1 := by nlinarith [sq_nonneg ((T : Matrix V V ℝ) i i - 1)]
    have lower : -1 ≤ (T : Matrix V V ℝ) i i := by
      nlinarith [sq_nonneg ((T : Matrix V V ℝ) i i + 1)]
    rcases le_or_gt 0 (eig i) with pos | neg
    · simpa [abs_of_nonneg pos] using mul_le_mul_of_nonneg_right upper pos
    · simpa [abs_of_neg neg] using mul_le_mul_of_nonpos_right lower neg.le

private noncomputable abbrev signs : Matrix V V ℝ := Matrix.of fun i j => 2 * G.adjMatrix ℝ i j - 1
private abbrev rows (Q : Matrix V V ℝ) := Q *ᵥ (1 : V → ℝ)
private abbrev order (V : Type*) [Fintype V] := (Fintype.card V : ℝ)
private noncomputable abbrev scale (V : Type*) [Fintype V] := Real.sqrt (order V)
omit [DecidableEq V] in
private lemma scale_sq : (scale V)^2 = order V := Real.sq_sqrt (Nat.cast_nonneg _)

omit [Fintype V] [DecidableEq V] in
private lemma sign_sq (i j : V) : (signs G i j)^2 = 1 := by
  by_cases h : G.Adj i j <;> simp [signs, adjMatrix_apply, h]; norm_num

private lemma rows_sq (Q : orthogonalGroup V ℝ) : ∑ i, (rows (Q : Matrix V V ℝ) i)^2 = order V := by
  let M : Matrix V V ℝ := Q
  have gram := (mem_orthogonalGroup_iff' (n := V) (R := ℝ)).mp Q.prop
  calc ∑ i, (rows M i)^2 = rows M ⬝ᵥ rows M := by simp [dotProduct, pow_two]
    _ = (1 : V → ℝ) ⬝ᵥ ((Mᵀ * M) *ᵥ (1 : V → ℝ)) := by
      rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
    _ = _ := by rw [show Mᵀ * M = 1 from gram]; simp [order, dotProduct]

private lemma gap (Q : orthogonalGroup V ℝ) :
    (∑ i, ∑ j, (signs G i j - scale V * (Q : Matrix V V ℝ) i j)^2) +
      scale V * (∑ i, (rows (Q : Matrix V V ℝ) i - 1)^2) =
    2 * scale V * (order V * (1 + scale V) - 2 * ((Q : Matrix V V ℝ) * G.adjMatrix ℝ).trace) := by
  let M : Matrix V V ℝ := Q
  let t := scale V
  have sq (i j) : (signs G i j - t * M i j)^2 = 1 + t^2 * (M i j)^2 -
      4*t * (M i j * G.adjMatrix ℝ j i) + 2*t * M i j := by
    have sym : G.adjMatrix ℝ j i = G.adjMatrix ℝ i j := G.isSymm_adjMatrix.apply _ _
    rw [sym]; have h := sign_sq G i j; dsimp [signs] at h ⊢; nlinarith [h]
  have rt (i) : (rows M i - 1)^2 = (rows M i)^2 - 2 * rows M i + 1 := by ring
  have sumRow (i) : ∑ j, M i j = rows M i := by simp [rows, Matrix.mulVec, dotProduct]
  have row (i) : ∑ j, (M i j)^2 = 1 := row_sq Q i
  have rs : ∑ i, (rows M i)^2 = order V := rows_sq Q
  change (∑ i, ∑ j, (signs G i j - t * M i j)^2) + t * (∑ i, (rows M i - 1)^2) = _
  have exp (i) : (∑ j, (signs G i j - t * M i j)^2) = order V + t^2 -
      4*t * (∑ j, M i j * G.adjMatrix ℝ j i) + 2*t * rows M i := by
    simp only [sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, row, sum_const, card_univ,
      nsmul_eq_mul, mul_one, sumRow, order]
  simp only [exp, rt, sum_add_distrib, sum_sub_distrib, ← mul_sum, rs, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  change _ = 2 * t * (order V * (1+t) - 2 * ∑ i, ∑ j, M i j * G.adjMatrix ℝ j i)
  dsimp only [order]; have ht := scale_sq (V := V); change t^2 = (Fintype.card V : ℝ) at ht
  nlinarith [congrArg (fun a : ℝ => (Fintype.card V : ℝ) * a) ht]


/-- **Koolen–Moulton energy deficit as two sums of squares.** For a finite simple graph of
order $n$, there exists a real orthogonal matrix $Q$ such that the squared entry differences
between $2A-J$ and $\sqrt n\,Q$, plus $\sqrt n$ times the squared errors of the row sums of
$Q$ from one, total $2\sqrt n\,[n(1+\sqrt n)-2E(G)]$. Here $A$ is adjacency, $J$ is all ones,
and $E(G)$ is the adjacency energy.

Source: E. R. van Dam, W. H. Haemers and J. H. Koolen, *Regular graphs with maximal energy
per vertex*, [§1, p. 1](https://arxiv.org/pdf/1210.8273#page=1), for the bound attributed
to Koolen and Moulton. This sum-of-squares identity is not stated there and is proved here. -/
public theorem adjacencyEnergy_deficit : ∃ Q : orthogonalGroup V ℝ,
    (∑ i, ∑ j, (2 * G.adjMatrix ℝ i j - 1 -
      Real.sqrt (Fintype.card V) * (Q : Matrix V V ℝ) i j)^2) +
      Real.sqrt (Fintype.card V) * (∑ i, (((Q : Matrix V V ℝ) *ᵥ 1) i - 1)^2) =
    2 * Real.sqrt (Fintype.card V) * ((Fintype.card V : ℝ) * (1 + Real.sqrt (Fintype.card V)) -
      2 * G.adjacencyEnergy) := by
  obtain ⟨Q, eq⟩ := (orthogonal_trace_max G).1
  exact ⟨Q, (gap G Q).trans (by rw [← eq])⟩

/-- **Koolen–Moulton bound on graph energy.** If $G$ is a finite simple graph on $n$
vertices, the sum of the absolute values of its adjacency eigenvalues, with multiplicities,
is at most $n(1+\sqrt n)/2$. No regularity or connectivity assumption is needed.

Source: V. Nikiforov, *Graphs and matrices with maximal energy*,
[pp. 1–2, discussion after (2)](https://arxiv.org/pdf/math/0603725#page=2), crediting
J. H. Koolen and V. Moulton, *Maximal Energy Graphs* (2001), for the bound. -/
public theorem adjacencyEnergy_le_koolenMoulton : G.adjacencyEnergy ≤
    (Fintype.card V : ℝ) * (1 + Real.sqrt (Fintype.card V)) / 2 := by
  cases isEmpty_or_nonempty V with
  | inl empty => simp [adjacencyEnergy]
  | inr ne =>
    obtain ⟨Q, eq⟩ := adjacencyEnergy_deficit G
    have pos : 0 < scale V := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    have lhs : 0 ≤ 2 * scale V * (order V * (1 + scale V) - 2 * G.adjacencyEnergy) :=
      eq ▸ by positivity
    have le := nonneg_of_mul_nonneg_right lhs (by linarith : 0 < 2 * scale V)
    change _ ≤ order V * (1 + scale V) / 2; linarith

private lemma equality_iff [Nonempty V] : G.adjacencyEnergy = order V * (1 + scale V) / 2 ↔
    ∃ Q : orthogonalGroup V ℝ, signs G = scale V • (Q : Matrix V V ℝ) ∧
      rows (Q : Matrix V V ℝ) = 1 := by
  have pos : 0 < scale V := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  constructor
  · intro eq; obtain ⟨Q, hit⟩ := (orthogonal_trace_max G).1
    have g := gap G Q
    change ((Q : Matrix V V ℝ) * G.adjMatrix ℝ).trace = _ at hit
    rw [hit, eq] at g
    let a (i j : V) := signs G i j - scale V * (Q : Matrix V V ℝ) i j
    let b (i : V) := rows (Q : Matrix V V ℝ) i - 1
    have ha (i) : 0 ≤ ∑ j, (a i j)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have sumA := sum_nonneg (s := univ) (fun i _ => ha i)
    have sumB : 0 ≤ ∑ i, (b i)^2 := sum_nonneg fun _ _ => sq_nonneg _
    change (∑ i, ∑ j, (a i j)^2) + scale V * (∑ i, (b i)^2) = _ at g
    have za : ∑ i, ∑ j, (a i j)^2 = 0 := by nlinarith [mul_nonneg pos.le sumB]
    have zb : ∑ i, (b i)^2 = 0 := by nlinarith
    refine ⟨Q, ?_, ?_⟩
    · ext i j; exact sub_eq_zero.mp (((sum_sq_eq_zero_iff univ (a i)).mp
        ((sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp za i (mem_univ i))) j (mem_univ j))
    · funext i; exact sub_eq_zero.mp ((sum_sq_eq_zero_iff univ b).mp zb i (mem_univ i))
  · rintro ⟨Q, mat, vec⟩
    have e (i j) : signs G i j = scale V * (Q : Matrix V V ℝ) i j := congrFun (congrFun mat i) j
    have v (i) : rows (Q : Matrix V V ℝ) i = 1 := congrFun vec i
    have g := gap G Q
    simp only [e, v, sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, mul_zero,
      add_zero] at g
    have attain := (orthogonal_trace_max G).2 (Set.mem_range_self Q)
    change ((Q : Matrix V V ℝ) * G.adjMatrix ℝ).trace ≤ G.adjacencyEnergy at attain
    apply le_antisymm (adjacencyEnergy_le_koolenMoulton G)
    have z := (mul_eq_zero.mp g.symm).resolve_left (by positivity : 2 * scale V ≠ 0)
    linarith

omit [DecidableEq V] in
private lemma row_signs (i : V) : rows (signs G) i = 2 * G.degree i - order V := by
  change (∑ j, signs G i j * 1) = _
  have degree : (∑ j, G.adjMatrix ℝ i j) = G.degree i := by
    simp [adjMatrix_apply, sum_boole, ← neighborFinset_eq_filter]
  simp only [signs, Matrix.of_apply, mul_one, sum_sub_distrib, ← mul_sum, degree, sum_const,
    card_univ, nsmul_eq_mul, order, mul_one]

omit [DecidableEq V] in
private lemma gram_signs (i j : V) : ((signs G) * (signs G)ᵀ) i j =
    4 * Fintype.card (G.commonNeighbors i j) - 2 * G.degree i - 2 * G.degree j + order V := by
  classical
  have degree (v : V) : (∑ k, G.adjMatrix ℝ v k) = G.degree v := by
    have := row_signs G v
    simp only [rows, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, signs, Matrix.of_apply,
      sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, order] at this
    linarith
  have common : (∑ k, G.adjMatrix ℝ i k * G.adjMatrix ℝ j k) =
      Fintype.card (G.commonNeighbors i j) := by
    have h := G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) 2 i j
    rw [@Fintype.card_congr _ _ (G.fintypeSetWalkLength i j 2) _
      (G.walkLengthTwoEquivCommonNeighbors i j), pow_two, Matrix.mul_apply] at h
    have sym (k) : G.adjMatrix ℝ k j = G.adjMatrix ℝ j k := G.isSymm_adjMatrix.apply _ _
    simpa only [sym] using h
  have calc' (k) : signs G i k * signs G j k = 4 * (G.adjMatrix ℝ i k * G.adjMatrix ℝ j k) -
      2 * G.adjMatrix ℝ i k - 2 * G.adjMatrix ℝ j k + 1 := by dsimp [signs]; ring
  simp only [Matrix.mul_apply, transpose_apply, calc', sum_add_distrib, sum_sub_distrib, ← mul_sum,
    degree, common, sum_const, card_univ, nsmul_eq_mul, mul_one, order]

private lemma hadamard_of_gram [Nonempty V]
    (gram : signs G * (signs G)ᵀ = order V • (1 : Matrix V V ℝ)) : (signs G).IsHadamard := by
  apply IsHadamard.of_mul_conjTranspose _ gram
  · exact (isRegular_iff_ne_zero.mpr (by exact_mod_cast Fintype.card_ne_zero : (order V) ≠ 0))
  · intro i j; by_cases h : G.Adj i j <;> norm_num [Unitary.mem_iff, signs, adjMatrix_apply, h]

/-- **Graph-energy equality as a regular Hadamard condition.** For a nonempty finite simple
graph with adjacency matrix $A$ and order $n$, set $H=2A-J$ where $J$ is all ones. The
energy attains $n(1+\sqrt n)/2$ exactly when $H$ is Hadamard and all its row sums equal
$+\sqrt n$. Its diagonal entries are $-1$, so the sign of the row sum matters.

Source: A. E. Brouwer, *Regular symmetric Hadamard matrices with constant diagonal*,
[§1, p. 1](https://aeb.win.tue.nl/preprints/rshcd.pdf#page=1), for the negative-type
Hadamard characterization of Koolen–Moulton energy equality. -/
public theorem adjacencyEnergy_eq_iff_hadamard [Nonempty V] :
    let n : ℝ := Fintype.card V
    let B := Matrix.of (fun i j : V => 2 * G.adjMatrix ℝ i j - 1)
    G.adjacencyEnergy = n * (1 + Real.sqrt n) / 2 ↔
      B.IsHadamard ∧ ∀ i, ∑ j, B i j = Real.sqrt n := by
  have ht := scale_sq (V := V)
  have pos : 0 < scale V := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  change _ ↔ (signs G).IsHadamard ∧ ∀ i, ∑ j, signs G i j = scale V
  rw [equality_iff]; constructor
  · rintro ⟨Q, mat, vec⟩
    have gram : signs G * (signs G)ᵀ = order V • (1 : Matrix V V ℝ) := by
      rw [mat, transpose_smul, smul_mul_assoc, mul_smul_comm,
        (mem_orthogonalGroup_iff V ℝ).mp Q.prop, smul_smul, ← pow_two, ht]
    refine ⟨hadamard_of_gram G gram, fun i => ?_⟩
    rw [mat]
    have v : ∑ j, (Q : Matrix V V ℝ) i j = 1 := by
      simpa [rows, Matrix.mulVec, dotProduct] using congrFun vec i
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum, v, mul_one]
  · rintro ⟨had, row⟩
    have gram : signs G * (signs G)ᵀ = order V • (1 : Matrix V V ℝ) := had.mul_conjTranspose
    let M := (scale V)⁻¹ • signs G
    have orth : M ∈ orthogonalGroup V ℝ := by
      rw [mem_orthogonalGroup_iff]; dsimp only [M]
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, gram, smul_smul, smul_smul]
      rw [← ht]; field_simp; simp
    refine ⟨⟨M,orth⟩, ?_, ?_⟩
    · change signs G = scale V • (scale V)⁻¹ • signs G; simp [smul_smul, pos.ne']
    · funext i; change (∑ j, ((scale V)⁻¹ * signs G i j) * 1) = 1
      simp only [mul_one, ← mul_sum, row, inv_mul_cancel₀ pos.ne']

private lemma equality_profile [Nonempty V] : G.adjacencyEnergy = order V * (1 + scale V) / 2 ↔
    (∀ i : V, 2 * (G.degree i : ℝ) = order V + scale V) ∧ ∀ i j : V, i ≠ j →
      4 * (Fintype.card (G.commonNeighbors i j) : ℝ) = order V + 2 * scale V := by
  have r (i) : (∑ j, signs G i j) = 2 * G.degree i - order V := by
    simpa [rows, Matrix.mulVec, dotProduct] using row_signs G i
  have criterion := adjacencyEnergy_eq_iff_hadamard G
  dsimp only at criterion; rw [criterion]
  change (signs G).IsHadamard ∧ (∀ i, ∑ j, signs G i j = scale V) ↔ _
  constructor
  · rintro ⟨had, row⟩
    have d (i) : 2 * (G.degree i : ℝ) = order V + scale V := by linarith [r i, row i]
    refine ⟨d, fun i j ne => ?_⟩
    have g := gram_signs G i j
    rw [show signs G * (signs G)ᵀ = order V • (1 : Matrix V V ℝ) from had.mul_conjTranspose] at g
    change order V * (1 : Matrix V V ℝ) i j = _ at g
    simp only [Matrix.one_apply, ne, ↓reduceIte, mul_zero] at g; linarith [d i, d j]
  · rintro ⟨d, c⟩
    have gram : signs G * (signs G)ᵀ = order V • (1 : Matrix V V ℝ) := by
      ext i j; change _ = order V * (1 : Matrix V V ℝ) i j
      by_cases eq : i = j
      · subst j; simp only [Matrix.mul_apply, transpose_apply, ← sq, sign_sq, sum_const,
          card_univ, nsmul_eq_mul, one_apply_eq, mul_one, order]
      · rw [gram_signs]; simp only [Matrix.one_apply, eq, ↓reduceIte, mul_zero]
        linarith [c i j eq, d i, d j]
    exact ⟨hadamard_of_gram G gram, fun i => by linarith [r i, d i]⟩

/-- **Koolen–Moulton equality characterized by strong regularity.** For a finite simple graph
on at least two vertices, equality in $E(G)\le n(1+\sqrt n)/2$ holds precisely for the
strongly regular parameters $(4t^2,\,2t^2+t,\,t^2+t,\,t^2+t)$ with $t$ a positive integer.
In particular every distinct vertex pair has the same number of common neighbors, whether
adjacent or not. The parameter convention here includes the complete graph on four vertices.

Source: A. E. Brouwer, *Regular symmetric Hadamard matrices with constant diagonal*,
[§1, p. 1](https://aeb.win.tue.nl/preprints/rshcd.pdf#page=1), for the integer parameters,
including the degenerate order-four case, and the Koolen–Moulton energy characterization. -/
public theorem adjacencyEnergy_eq_koolenMoulton_iff [Nontrivial V] :
    G.adjacencyEnergy = (Fintype.card V : ℝ) * (1 + Real.sqrt (Fintype.card V)) / 2 ↔
      ∃ t : ℕ, 0 < t ∧ G.IsSRGWith (4*t^2) (2*t^2+t) (t^2+t) (t^2+t) := by
  rw [equality_profile]; constructor
  · rintro ⟨deg, common⟩
    obtain ⟨i,j,ne⟩ := exists_pair_ne V
    let k := G.degree i; let c := Fintype.card (G.commonNeighbors i j)
    have d : 2*(k:ℝ) = order V + scale V := deg i
    have h : 4*(c:ℝ) = order V + 2*scale V := common i j ne
    have pos : 0 < scale V := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    have le : k ≤ 2*c := by exact_mod_cast (show (k:ℝ) ≤ 2*c by linarith)
    let t := 2*c-k
    have tval : (t:ℝ) = 2*c-k := by dsimp only [t]; rw [Nat.cast_sub le]; push_cast; rfl
    have root : scale V = 2*t := by linarith
    have nval := scale_sq (V := V); rw [root] at nval
    have n' : order V = 4*(t:ℝ)^2 := by nlinarith
    have k' (x) : G.degree x = 2*t^2+t := by
      exact_mod_cast (show (G.degree x : ℝ) = 2*(t:ℝ)^2+t by linarith [deg x])
    have c' (x y) (xy : x ≠ y) : Fintype.card (G.commonNeighbors x y) = t^2+t := by
      exact_mod_cast (show (Fintype.card (G.commonNeighbors x y) : ℝ) = (t:ℝ)^2+t by
        linarith [common x y xy])
    refine ⟨t, by exact_mod_cast (show (0:ℝ) < t by linarith), ?_⟩
    exact ⟨by exact_mod_cast n', k', fun x y adj => c' x y adj.ne, fun x y xy _ => c' x y xy⟩
  · rintro ⟨t, _, h⟩
    have n' : order V = 4*(t:ℝ)^2 := by dsimp [order]; exact_mod_cast h.card
    have root : scale V = 2*t := by
      have ht := scale_sq (V := V); have nn := Real.sqrt_nonneg (order V); change 0 ≤ scale V at nn
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    constructor
    · intro i; rw [h.regular i, n', root]; push_cast; ring
    · intro i j xy
      have count : Fintype.card (G.commonNeighbors i j) = t^2+t := by
        by_cases adj : G.Adj i j
        · exact h.of_adj i j adj
        · exact h.of_not_adj xy adj
      rw [count, n', root]; push_cast; ring


/-- **Graph energy is the adjacency nuclear norm.** For a finite simple graph the sum of
absolute adjacency eigenvalues is the sum of the singular values of the same real matrix.
Both count multiplicities, including when the adjacency matrix is singular.

Source: V. Nikiforov, *Graphs and matrices with maximal energy*,
[p. 1, notation following the abstract](https://arxiv.org/pdf/math/0603725#page=1), for
matrix energy and the relation between Hermitian eigenvalues and singular values. -/
public theorem adjacencyEnergy_eq_nuclearNorm : G.adjacencyEnergy =
    MathlibExt.LinearAlgebra.Matrix.LowRankRecovery.nuclearNorm (G.adjMatrix ℝ) := by
  classical
  let A := G.adjMatrix ℝ
  let T := A.toEuclideanLin
  let N := Fintype.card V
  have dim : Module.finrank ℝ (EuclideanSpace ℝ V) = N := finrank_euclideanSpace
  have gram : T.adjoint ∘ₗ T = (A*A).toEuclideanLin := by
    have hA : Aᴴ = A := (herm G).eq
    rw [show T.adjoint = A.toEuclideanLin from
      (toEuclideanLin_conjTranspose_eq_adjoint A).symm.trans
      (congrArg toEuclideanLin hA)]
    exact (Matrix.toLpLin_mul 2 2 2 A A).symm
  let e := (herm G).eigenvalues
  have char : (T.adjoint ∘ₗ T).charpoly = (diagonal (fun i => e i ^ 2)).charpoly := by
    rw [gram, toEuclideanLin_eq_toLin_orthonormal, charpoly_toLin]
    let C := Unitary.conjStarAlgAut ℝ _ (herm G).eigenvectorUnitary
    have spec : A = C (diagonal e) := (herm G).spectral_theorem
    rw [spec, ← map_mul, diagonal_mul_diagonal, show (fun i => e i * e i) = (fun i => e i ^ 2) from
      funext (fun _ => (pow_two _).symm), Unitary.conjStarAlgAut_apply, charpoly_mul_comm,
      ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  let u := T.isSymmetric_adjoint_comp_self.eigenvalues dim
  have roots : (univ : Finset (Fin N)).val.map u = univ.val.map (fun i => e i ^ 2) := by
    have h := T.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues dim
    rw [char, charpoly_diagonal, Polynomial.roots_prod] at h
    · simpa [u, -map_pow] using h.symm
    · exact prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  have sums := congrArg (fun s : Multiset ℝ => (s.map Real.sqrt).sum) roots
  change (univ.val.map u |>.map Real.sqrt).sum = _ at sums
  simp only [Multiset.map_map, Function.comp_def, Real.sqrt_sq_eq_abs] at sums
  change (∑ i : Fin N, Real.sqrt (u i)) = ∑ i, |e i| at sums
  change (∑ i, |e i|) = T.singularValues.sum _
  rw [← sums, Finsupp.sum_of_support_subset (s := range N) _ ?_ _ (by simp),
    ← Fin.sum_univ_eq_sum_range]
  · exact sum_congr rfl fun i _ => (T.singularValues_fin dim i).symm
  · intro i hi; apply mem_range.mpr; by_contra! bad
    exact (Finsupp.mem_support_iff.mp hi) (T.singularValues_of_finrank_le (dim ▸ bad))


/-- **Degree deviations controlled by the graph-energy deficit.** Write $n$ for the order
of a finite simple graph, $s=\sqrt n$ and $E$ for its adjacency energy. Then
$\sum_v(2d(v)-n-s)^2\le 2s(n+s)[n(1+s)-2E]$. This quantitative estimate applies before
equality: an energy close to the bound limits deviations from the extremal degree.

Source: V. Nikiforov, *Graphs and matrices with maximal energy*,
[pp. 1–2](https://arxiv.org/pdf/math/0603725#page=2), for the Koolen–Moulton upper bound.
This finite degree-deviation estimate with the displayed constant is proved here. -/
public theorem adjacencyEnergy_degree_deviation :
    let n : ℝ := Fintype.card V; let s := Real.sqrt n
    ∑ v, (2 * (G.degree v : ℝ) - n - s)^2 ≤
      2*s*(n+s) * (n*(1+s) - 2*G.adjacencyEnergy) := by
  let n := order V; let s := scale V
  obtain ⟨Q, eq⟩ := adjacencyEnergy_deficit G
  let residual (i j : V) := signs G i j - s * (Q : Matrix V V ℝ) i j
  let v (i : V) := rows (Q : Matrix V V ℝ) i - 1
  have id (i) : 2 * (G.degree i : ℝ) - n - s = (∑ j, residual i j) + s*v i := by
    have total : (∑ j, signs G i j) = rows (signs G) i := by simp [rows, Matrix.mulVec, dotProduct]
    have qt : (∑ j, (Q : Matrix V V ℝ) i j) = rows (Q : Matrix V V ℝ) i := by
      simp [rows, Matrix.mulVec, dotProduct]
    simp only [residual, sum_sub_distrib, ← mul_sum, total, qt, row_signs, v, n]; ring
  have bound (i) : (2 * (G.degree i : ℝ) - n - s)^2 ≤
      (n+s) * ((∑ j, (residual i j)^2) + s*(v i)^2) := by
    have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := residual i)
    have nn := sum_nonneg (s := univ) (fun j _ => sq_nonneg (residual i j - v i))
    have expand (j) : (residual i j - v i)^2 = (residual i j)^2 - 2 * v i * residual i j +
        (v i)^2 := by ring
    simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul] at nn
    rw [id]; change _ ≤ (n+s) * _
    change (∑ j, residual i j)^2 ≤ n * ∑ j, (residual i j)^2 at cs
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    change 0 ≤ _ - _ + n * (v i)^2 at nn
    nlinarith [mul_nonneg hs nn]
  have le := sum_le_sum (s := univ) (fun i _ => bound i)
  simp only [← mul_sum, sum_add_distrib] at le
  change (∑ i, ∑ j, (residual i j)^2) + s * (∑ i, (v i)^2) = _ at eq
  change _ ≤ (n+s)*((∑ i, ∑ j, (residual i j)^2) + s*(∑ i, (v i)^2)) at le
  rw [eq] at le; dsimp only; dsimp only [n, s, order, scale] at le; linarith only [le]

end SimpleGraph
