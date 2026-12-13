/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Cayley
public import MathlibExt.Combinatorics.SimpleGraph.KirchhoffEffectiveResistance
public import MathlibExt.Probability.Distributions.PoissonBinomial
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Star
import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common edges of uniform labeled trees

Fix a graph on the labels and draw a uniform Cayley tree on the same vertices.
The number of common undirected edges has a Poisson-binomial distribution, with one
parameter for each Laplacian eigenvalue of the template divided by the vertex count.
These independent Bernoulli variables describe the **law of the count**: the events
that individual template edges are present in the sampled tree need not be independent.

Weight every template edge by $z$ and every other edge of the complete graph by one.
The weighted matrix-tree theorem turns the overlap generating function into a grounded
determinant. Adding the all-ones matrix restores the constant eigenvector and turns
this into the full determinant of $I+(z-1)L/n$ after normalization by Cayley's count.
Coefficient comparison gives the complete law, and two derivatives give its moments.

For a tree template the mean is always $2(n-1)/n$, but the variance depends on the
squared degrees. The Poisson-binomial bound gives Poisson(2) limiting atoms for trees
with maximum degree $o(n)$. A star is different: its overlap is the degree of its hub,
one plus a binomial variable. For two independent uniform trees we average the bound
over the template. The exact degree second moment from the star calculation gives both
the pair variance and the explicit error bound without any maximum-degree cutoff.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[§20.1, printed pp. 445–446](https://www.math.cmu.edu/~af1p/Book.pdf#page=455), for the
uniform labeled-tree model. The spectral identification, bounds and constants are derived here.
-/

noncomputable section
open Finset Matrix Polynomial ProbabilityTheory Filter Topology SimpleGraph
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
open MathlibExt.GraphTheory.KirchhoffEffectiveResistanceWanted
open scoped Matrix BigOperators
namespace MathlibExt.Combinatorics.CayleyTreeEdgeOverlap

private abbrev V (n : ℕ) := Fin n

/-- **Labeled tree outcomes.** A sample is a simple graph on the full vertex set
which is a tree, not a tree shape modulo relabeling.

Source: Frieze–Karoński, [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public abbrev LabeledTree (n : ℕ) := {G : SimpleGraph (Fin n) // G.IsTree}

private abbrev Tree (n : ℕ) := LabeledTree n

private noncomputable instance (n : ℕ) : Fintype (Tree n) := Fintype.ofFinite _

private lemma total {n} (hn : 2 ≤ n) : Fintype.card (Tree n) = n ^ (n - 2) := by
  classical
  have h := cayley_formula hn
  rw [numSpanningTrees_eq_card_trees] at h
  rw [← h, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun G ↦ by simp))

/-- **Edge overlap.** Count undirected edges of the two graphs' intersection, not
common incidences or edges in one chosen orientation.

Source: derived here for Frieze–Karoński's
[§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
@[expose] public def overlap {n} (H U : SimpleGraph (Fin n)) := Nat.card (H ⊓ U).edgeSet

private def E {n} (f : Tree n → ℝ) := (∑ T, f T) / Fintype.card (Tree n)

/-- **Average over all labeled trees.** Divide the sum over trees by their number. This is
a uniform expectation when the sample space is nonempty. With no vertices there are no
trees, so the quotient returns zero even for the constant function one.

Source: Frieze–Karoński,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455), for the model. -/
public def average {n} (f : LabeledTree n → ℝ) := E f

private def J (n : ℕ) : Matrix (V n) (V n) ℝ := of (fun _ _ ↦ 1)

private def lap {n} (H : SimpleGraph (V n)) : Matrix (V n) (V n) ℝ := by
  classical
  exact H.lapMatrix ℝ

private lemma herm {n} (H : SimpleGraph (V n)) : (lap H).IsHermitian := by
  classical
  exact H.isHermitian_lapMatrix ℝ

private def K {n} (H : SimpleGraph (V n)) (z : ℝ) := lap (⊤ : SimpleGraph (V n)) + (z - 1) • lap H

private lemma row_sum {n} (H : SimpleGraph (V n)) (i : V n) : ∑ j, lap H i j = 0 := by
  classical
  have h := congrFun (H.lapMatrix_mulVec_one_eq_zero (R := ℝ)) i
  simpa [lap, mulVec, dotProduct] using h

private lemma kernel_sum {n} (H : SimpleGraph (V n)) (z : ℝ) (i : V n) : ∑ j, K H z i j = 0 := by
  simp [K, ← mul_sum, row_sum, sum_add_distrib]
open scoped Classical in
private def condW {n} (H : SimpleGraph (V n)) (z : ℝ) (e : Sym2 (V n)) :=
    if e ∈ H.edgeSet then z else 1

private def deg {n} (G : SimpleGraph (V n)) (i : V n) := Nat.card (G.neighborSet i)

private lemma degree_eq {n} (G : SimpleGraph (V n)) (i : V n) [Fintype (G.neighborSet i)] :
    G.degree i = deg G i := by
  rw [deg, Nat.card_eq_fintype_card]
  simp

private lemma deg_top {n} (i : V (n + 1)) : deg ⊤ i = n := by
  classical
  let e : ((⊤ : SimpleGraph (V (n + 1))).neighborSet i) ≃ {j : V (n + 1) // j ≠ i} :=
      Equiv.subtypeEquivRight (fun _ ↦ ne_comm)
  rw [deg, Nat.card_congr e, ← Nat.card_congr (finSuccAboveEquiv i), Nat.card_fin]
open scoped Classical in
private lemma lap_entry {n} (H : SimpleGraph (V n)) (i j : V n) :
    lap H i j = (if i = j then deg H i else 0 : ℝ) - (if H.Adj i j then 1 else 0) := by
  classical
  simp [lap, lapMatrix, degMatrix, diagonal_apply, adjMatrix_apply, degree_eq]

private lemma weighted_K {n} (H : SimpleGraph (V n)) (z : ℝ) :
    EndpointMapMultigraph.laplacian (fun d : (⊤ : SimpleGraph (V n)).Dart ↦ d.fst) (fun d ↦
        d.snd) (fun d ↦ condW H z d.edge / 2) = K H z := by
  classical
  ext i j
  rw [EndpointMapMultigraph.laplacian_dart_apply]
  simp only [K, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lap_entry]
  by_cases eq : i = j
  · subst j
    simp only [ite_true, SimpleGraph.irrefl, ite_false, sub_zero]
    unfold condW
    let s := (⊤ : SimpleGraph (V n)).neighborFinset i
    have h (j : V n) : (if s(i, j) ∈ H.edgeSet then z else 1) = 1 +
        (if H.Adj i j then z - 1 else 0) := by
      by_cases a : H.Adj i j <;> simp [a]
    simp_rw [h, sum_add_distrib]
    rw [sum_const, ← sum_filter, sum_const]
    have f : s.filter (H.Adj i) = H.neighborFinset i := by
      ext j
      simp only [s, mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
      exact fun a ↦ a.ne
    change _ + (s.filter (H.Adj i)).card • _ = _
    rw [f]
    simp only [nsmul_eq_mul, card_neighborFinset_eq_degree, degree_eq, mul_one]
    ring
  · by_cases a : H.Adj i j <;> simp [eq, a, condW]
    ring

private def rootMinor {n} (A : Matrix (V n) (V n) ℝ) (r : V n) :=
    (A.submatrix (Subtype.val : {x : V n // x ≠ r} → V n) Subtype.val).det

private lemma weighted_count {n} (H : SimpleGraph (V n)) (z : ℝ) (r : V n) :
    (∑ T : Tree n, z ^ (overlap H T.val)) = rootMinor (K H z) r := by
  classical
  let G : SimpleGraph (V n) := ⊤
  let S := {T : G.Subgraph // IsSpanningTree T}
  let := Fintype.ofFinite S
  let e : S ≃ Tree n := (spanningTreeSubgraphEquiv G).trans (Equiv.subtypeEquivRight (fun T ↦
      by simp [G]))
  have w := weighted_matrix_tree G (condW H z) r
  rw [weighted_K, finsum_eq_sum_of_fintype] at w
  unfold rootMinor
  rw [← w, ← Equiv.sum_comp e]
  apply sum_congr rfl
  intro T _
  let U := (e T).val
  have eq : T.val.edgeSet = U.edgeSet := by
    ext b
    induction b using Sym2.inductionOn with | _ i j => rfl
  rw [eq, finprod_mem_eq_toFinset_prod]
  unfold condW
  rw [← prod_filter, prod_const]
  congr 1
  unfold overlap
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  apply congrArg Finset.card
  ext b
  induction b using Sym2.inductionOn with | _ i j => simp [U, and_comm]

-- Replacing row r by a single unit vector and then column r by its column sum
-- leaves a single nonzero entry in that column. Its minor is independent of i.
private lemma adj_constant {n} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (rows : ∀ i, ∑ j, A i j =
    0) (i r : Fin (n + 1)) : A.adjugate i r = rootMinor A r := by
  classical
  let B := A.updateRow r (Pi.single i 1)
  let C := B.updateCol r (fun j ↦ ∑ k, B j k)
  have upd := B.det_updateCol_sum r (fun _ ↦ (1 : ℝ))
  simp only [one_smul] at upd
  have col (j) : C j r = (if j = r then 1 else 0) := by
    simp only [C, updateCol_self]
    by_cases h : j = r <;> simp [B, h, Matrix.updateRow_apply, rows, Pi.single_apply]
  have minor : C.submatrix r.succAbove r.succAbove = A.submatrix r.succAbove r.succAbove := by
    ext a b
    simp [C, B, Matrix.updateRow_apply, Fin.succAbove_ne]
  let e := finSuccAboveEquiv r
  have eq := det_submatrix_equiv_self e (A.submatrix (Subtype.val : {k : Fin (n + 1) // k ≠ r} →
      Fin (n + 1)) Subtype.val)
  rw [adjugate_apply]
  change B.det = _
  rw [← upd]
  change C.det = _
  rw [det_succ_column C r, Finset.sum_eq_single r]
  · have sign : (-1 : ℝ) ^ (r.val + r.val) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp [col, minor, ← eq, rootMinor, sign]
    rfl
  · intro j _ ne
    simp [col, ne]
  · simp

private lemma augment {n} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (rows : ∀ i, ∑ j, A i j =
    0) (val : ℝ) (same : ∀ r, rootMinor A r = val) : (A + J (n + 1)).det = (n + 1 :
    ℝ) ^ 2 * val := by
  classical
  have det0 : A.det = 0 := by
    have e := A.det_updateCol_sum 0 (fun _ ↦ (1 : ℝ))
    simp only [one_smul, rows] at e
    rw [← e, det_succ_column _ 0]
    simp
  rw [show J (n + 1) = vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) by ext; simp [J, vecMulVec]]
  change (A + vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))).det = _
  rw [Matrix.det_add_vecMulVec, det0, zero_add]
  simp [mulVec, dotProduct, adj_constant A rows, same]
  ring

private lemma full_det {n} (hn : 2 ≤ n) (H : SimpleGraph (V n)) (z : ℝ) :
    E (fun T ↦ z ^ (overlap H T.val)) = (1 + ((z - 1) / (n : ℝ)) • lap H).det := by
  classical
  cases n with
  | zero =>
    omega
  | succ m =>
    let N : ℝ := m + 1
    have nz : N ≠ 0 := by
      dsimp [N]
      positivity
    have eq := augment (K H z) (kernel_sum H z) _ (fun r ↦ (weighted_count H z r).symm)
    have mat : K H z + J (m + 1) = N • (1 + ((z - 1) / N) • lap H) := by
      rw [K, smul_add, smul_smul, show N * ((z - 1) / N) = z - 1 by field_simp]
      ext i j
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.smul_apply]
      unfold J
      simp only [Matrix.of_apply, smul_eq_mul]
      rw [lap_entry]
      by_cases ne : i = j <;> simp [ne, N, Matrix.one_apply, deg_top]
      ring
    rw [mat, det_smul, Fintype.card_fin] at eq
    rw [E, total hn, Nat.cast_pow, Nat.cast_add_one]
    change _ / N ^ (m + 1 - 2) = _
    have poweq : N ^ (m + 1) = N ^ (m + 1 - 2) * N ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    apply (div_eq_iff (pow_ne_zero _ nz)).mpr
    rw [poweq] at eq
    change _ = N ^ 2 * _ at eq
    apply (mul_left_inj' (pow_ne_zero 2 nz)).mp
    linear_combination - eq

/-- **Spectral Bernoulli parameters.** Take all Laplacian eigenvalues of the template,
including zero, and divide them by the number of labels. The spectral variables
describe the overlap count, not independent indicators on the template edges.

Source: identification derived here for the uniform Cayley model of Frieze–Karoński,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
@[expose] public def parameters {n} (H : SimpleGraph (Fin n)) : Fin n → ℝ := by
  classical
  exact fun i ↦ (H.isHermitian_lapMatrix ℝ).eigenvalues i / n

private lemma pars {n} (H : SimpleGraph (V n)) (i : V n) :
    parameters H i = (herm H).eigenvalues i / n := rfl

-- Diagonalize only after adding back the constant mode and normalizing.
private lemma diag_det {n} (A : Matrix (V n) (V n) ℝ) (h : A.IsHermitian) (t : ℝ) :
    (1 + t • A).det = ∏ i, (1 + t * h.eigenvalues i) := by
  let e := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have spec : A = e (diagonal h.eigenvalues) := by
    simpa [e, Function.comp_def] using h.spectral_theorem
  have eq : 1 + t • A = e (diagonal (fun i ↦ 1 + t * h.eigenvalues i)) := by
    have split : diagonal (fun i ↦ 1 + t * h.eigenvalues i) = 1 + t • diagonal h.eigenvalues := by
      ext i j
      by_cases q : i = j <;> simp [q]
    rw [split, map_add, map_one, map_smul, ← spec]
  rw [eq]
  unfold e
  rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul]
  simp

private lemma pgf {n} (hn : 2 ≤ n) (H : SimpleGraph (V n)) (z : ℝ) :
    E (fun T ↦ z ^ overlap H T.val) = ∏ i, (1 + (z - 1) * parameters H i) := by
  rw [full_det hn, diag_det _ (herm H)]
  apply prod_congr rfl
  intro i _
  rw [pars]
  ring

-- Nonnegativity is Laplacian positivity. A parameter above one would force a
-- positive real zero of a generating function with strictly positive values there.
private lemma par_range {n} (hn : 2 ≤ n) (H : SimpleGraph (V n)) (i : V n) :
    parameters H i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have p : 0 ≤ parameters H i := by
    rw [pars]
    apply div_nonneg _ (by positivity)
    exact (H.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i
  refine ⟨p, ?_⟩
  by_contra! large
  let z := 1 - (parameters H i)⁻¹
  have pos : 0 < z := by
    unfold z
    have := inv_lt_one_of_one_lt₀ large
    linarith
  have h := pgf hn H z
  have zero : 1 + (z - 1) * parameters H i = 0 := by
    unfold z
    field_simp [(lt_trans zero_lt_one large).ne']
    ring
  rw [Finset.prod_eq_zero (mem_univ i) zero] at h
  have nz : 0 < Fintype.card (Tree n) := by
    rw [total hn]
    positivity
  have : Nonempty (Tree n) := Fintype.card_pos_iff.mp nz
  have positive : 0 < E (fun T ↦ z ^ overlap H T.val) := by
    unfold E
    exact div_pos (sum_pos (fun _ _ ↦ by positivity) univ_nonempty) (by positivity)
  exact positive.ne' h

private noncomputable def poly {n} (H : SimpleGraph (V n)) : ℝ[X] :=
    C ((Fintype.card (Tree n) : ℝ)⁻¹) * ∑ T : Tree n, X ^ overlap H T.val

private def pb {n} (p : Fin n → ℝ) : ℝ[X] := ∏ i, (C (p i) * X + C (1 - p i))

private lemma eval_poly {n} (H : SimpleGraph (V n)) (z : ℝ) :
    (poly H).eval z = E (fun T ↦ z ^ overlap H T.val) := by
  simp [poly, E, eval_finsetSum, div_eq_mul_inv, mul_comm]

private lemma poly_eq {n} (hn : 2 ≤ n) (H : SimpleGraph (V n)) : poly H = pb (parameters H) := by
  apply Polynomial.funext
  intro z
  rw [eval_poly, pgf hn]
  simp only [pb, eval_prod, eval_add, eval_mul, eval_X, eval_C]
  apply prod_congr rfl
  intro i _
  ring

private lemma pb_coeff {n} (p : Fin n → ℝ) (k : ℕ) : (pb p).coeff k = poissonBinomialPMF p k := by
  classical
  unfold pb poissonBinomialPMF
  rw [prod_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib, prod_const, ← map_prod, ← map_prod, mul_comm (C _), mul_assoc, ← C_mul,
    coeff_X_pow_mul', coeff_C]
  split_ifs <;> first | rfl | omega

/-- **Overlap frequency for a fixed template.** On a nonempty label set draw one uniform
tree on the same labels as the fixed graph. With no labels the averaging convention gives
zero for every atom, not a probability distribution.

Source: the uniform tree model is Frieze–Karoński,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455); the overlap law is derived here. -/
public def overlapMass {n} (H : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
    E (fun T ↦ if overlap H T.val = k then 1 else 0)

private lemma mass_coeff {n} (H : SimpleGraph (V n)) (k : ℕ) :
    overlapMass H k = (poly H).coeff k := by
  simp [overlapMass, E, poly, coeff_C_mul, coeff_X_pow, div_eq_mul_inv, mul_comm, eq_comm]

/-- **Exact spectral overlap distribution on at least two labels.** It is Poisson-binomial
with the scaled Laplacian eigenvalues of the template. The claim concerns the scalar count and does
not assert independence of the original edge indicators.

Source: derived here from the weighted matrix-tree theorem for Frieze–Karoński's
[§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem spectral_law {n} (hn : 2 ≤ n) (H : SimpleGraph (Fin n)) (k : ℕ) :
    overlapMass H k = poissonBinomialPMF (parameters H) k := by
  rw [mass_coeff, poly_eq hn, pb_coeff]

private def oneD (f : ℝ[X]) := f.derivative.eval 1

private def twoD (f : ℝ[X]) := f.derivative.derivative.eval 1

private lemma derivatives {n} (p : Fin n → ℝ) :
    (pb p).eval 1 = 1 ∧ oneD (pb p) = ∑ i, p i ∧ twoD (pb p) = (∑ i, p i) ^ 2 - ∑ i, p i ^ 2 := by
  induction n with
  | zero =>
    simp [pb, oneD, twoD]
  | succ n ih =>
    let a := p 0
    let q := Fin.tail p
    obtain ⟨v, d, dd⟩ := ih q
    have e : pb p = (C a * X + C (1 - a)) * pb q := by
      simp [pb, Fin.prod_univ_succ, q, a, Fin.tail]
    unfold oneD twoD at *
    rw [e]
    simp only [derivative_mul, derivative_add, derivative_C, derivative_X, zero_mul, zero_add,
      add_zero, mul_one, eval_add, eval_mul, eval_C, eval_X, v, d, dd, Fin.sum_univ_succ]
    change _ ∧ _ = p 0 + ∑ i, q i ∧ _ = (p 0 + ∑ i, q i) ^ 2 - (p 0 ^ 2 + ∑ i, q i ^ 2)
    dsimp [a]
    refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma evalD {n} (H : SimpleGraph (V n)) :
    oneD (poly H) = E (fun T ↦ (overlap H T.val : ℝ)) ∧ twoD (poly H) = E (fun T ↦
    (overlap H T.val : ℝ) * ((overlap H T.val : ℝ) - 1)) := by
  have mon (k : ℕ) : twoD (X ^ k) = (k : ℝ) * (k - 1 : ℝ) := by
    cases k with
    | zero =>
      simp [twoD]
    | succ k =>
      simp [twoD, derivative_X_pow, derivative_mul]
  constructor
  · simp [oneD, poly, E, derivative_X_pow, eval_finsetSum, div_eq_mul_inv, mul_comm]
  · have h (k : ℕ) := mon k
    unfold twoD at h ⊢
    simp [poly, E, eval_finsetSum, h, div_eq_mul_inv, mul_comm]

private lemma meanE {n} (hn : 2 ≤ n) (H : SimpleGraph (V n)) :
    E (fun T ↦ (overlap H T.val : ℝ)) = ∑ i, parameters H i := by
  rw [←(evalD H).1, poly_eq hn, (derivatives _).2.1]

private lemma lin {n} (f g : Tree n → ℝ) : E (fun T ↦ f T + g T) = E f + E g := by
  simp [E, sum_add_distrib, add_div]

private lemma constE {n} (hn : 2 ≤ n) (x : ℝ) : E (fun _ : Tree n ↦ x) = x := by
  simp [E, total hn]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]

private lemma varE {n} (hn : 2 ≤ n) (H : SimpleGraph (V n)) (m : ℝ) (hm : m = ∑ i, parameters H i) :
    E (fun T ↦ ((overlap H T.val : ℝ) - m) ^ 2) = m - ∑ i, parameters H i ^ 2 := by
  have a := (evalD H).2
  rw [poly_eq hn, (derivatives _).2.2, ← hm] at a
  have b := (meanE hn H).trans hm.symm
  have eq (x : ℝ) : (x - m) ^ 2 = x * (x - 1) + (1 - 2 * m) * x + m ^ 2 := by
    ring
  simp_rw [eq]
  rw [lin, lin, constE hn, ← a, show E (fun T : Tree n ↦ (1 - 2 * m) * (overlap H T.val : ℝ)) =
    (1 - 2 * m) * E (fun T : Tree n ↦ (overlap H T.val : ℝ)) by unfold E; rw [← mul_sum,
    mul_div_assoc], b]
  ring

private lemma trace2 {n} (H : SimpleGraph (V n)) :
    (lap H * lap H).trace = ∑ i, (herm H).eigenvalues i ^ 2 := by
  let h := herm H
  let e := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have spec : lap H = e (diagonal h.eigenvalues) := by
    simpa [h, e, Function.comp_def] using h.spectral_theorem
  conv_lhs => rw [spec, ← map_mul, diagonal_mul_diagonal]
  unfold e
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  simp [trace_diagonal, pow_two]

private lemma traces {n} (H : SimpleGraph (V n)) :
    (lap H).trace = ∑ i, (deg H i : ℝ) ∧ (lap H * lap H).trace = ∑ i, ((deg H i : ℝ) ^ 2 +
    deg H i) := by
  classical
  refine ⟨by simp [Matrix.trace, Matrix.diag, lap_entry], ?_⟩
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  change ∑ j, lap H i j * lap H j i = _
  have eq : (∑ j ∈ univ.erase i, lap H i j * lap H j i) = (deg H i : ℝ) := by
    have term (j) (hj : j ∈ univ.erase i) :
        lap H i j * lap H j i = (if H.Adj i j then (1 : ℝ) else 0) := by
      have ne := (mem_erase.mp hj).1
      by_cases a : H.Adj i j <;> simp [lap_entry, ne, Ne.symm ne, a, H.adj_comm]
    rw [sum_congr rfl term, sum_boole]
    have seteq : (univ.erase i).filter (H.Adj i) = H.neighborFinset i := by
      ext j
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset,
        and_iff_right_iff_imp]
      exact fun a ↦ a.ne.symm
    rw [seteq, card_neighborFinset_eq_degree, degree_eq]
  rw [← sum_erase_add _ _ (mem_univ i), eq]
  simp [lap_entry]
  ring

private lemma sums {n} (H : SimpleGraph (V n)) :
    (∑ i, parameters H i) = (∑ i, (deg H i : ℝ)) / n ∧ (∑ i, parameters H i ^ 2) = (∑ i,
    ((deg H i : ℝ) ^ 2 + deg H i)) / (n : ℝ) ^ 2 := by
  have tr : (lap H).trace = ∑ i, (herm H).eigenvalues i := by
    simpa using (herm H).trace_eq_sum_eigenvalues
  simp_rw [pars, div_pow, ← sum_div]
  rw [← tr, ← trace2, (traces H).1, (traces H).2]
  exact ⟨rfl, rfl⟩

private lemma hand {n} (h : 2 ≤ n) {T : SimpleGraph (V n)} (tree : T.IsTree) :
    (∑ i, (deg T i : ℝ)) = 2 * (n - 1 : ℝ) := by
  classical
  have a := T.sum_degrees_eq_twice_card_edges
  have b := tree.card_edgeFinset
  simp only [Fintype.card_fin] at b
  simp_rw [degree_eq] at a
  rw [← Nat.cast_sum]
  have m : (∑ i, deg T i) = 2 * (n - 1) := by
    omega
  rw [m]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  ring

private def μ (n : ℕ) := 2 * (n - 1 : ℝ) / n

private def cost {n} (H : SimpleGraph (V n)) := (∑ i, ((deg H i : ℝ) ^ 2 + deg H i)) / (n : ℝ) ^ 2

private lemma mu_tree {n} (hn : 2 ≤ n) {H : SimpleGraph (V n)} (tr : H.IsTree) :
    ∑ i, parameters H i = μ n := by
  rw [(sums H).1, hand hn tr]
  rfl

/-- **Conditional mean and variance.** For any fixed template tree, the mean is
$2(n-1)/n$. Its variance is smaller by the squared Laplacian eigenvalue sum divided
by $n^2$, or equivalently by the indicated expression in vertex degrees.

Source: derived here from the spectral overlap law for Frieze–Karoński
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem tree_moments {n} (hn : 2 ≤ n) (H : SimpleGraph (Fin n)) (tr : H.IsTree) :
    average (fun T : LabeledTree n ↦ (overlap H T.val : ℝ)) = 2 * (n - 1 : ℝ) / n ∧
    average (fun T : LabeledTree n ↦ ((overlap H T.val : ℝ) - 2 * (n - 1 : ℝ) / n) ^ 2) =
      2 * (n - 1 : ℝ) / n -
        ((∑ i, (Nat.card (H.neighborSet i) : ℝ) ^ 2) + 2 * (n - 1 : ℝ)) / (n : ℝ) ^ 2 := by
  refine ⟨(meanE hn H).trans (mu_tree hn tr), ?_⟩
  change E (fun T : Tree n ↦ ((overlap H T.val : ℝ) - μ n) ^ 2) = μ n - _
  rw [varE hn H (μ n) (mu_tree hn tr).symm, (sums H).2, sum_add_distrib, hand hn tr]
  rfl

private lemma star_deg {n} (r i : V n) : deg (starGraph r) i = if i = r then n - 1 else 1 := by
  rw [← degree_eq]
  by_cases h : i = r
  · subst i
    simp [degree_starGraph_center]
  · rw [degree_starGraph_of_ne_center h, ite_eq_right h]

/-- **Star overlap is degree.** This is an identity of edge sets up to their incidence
bijection with the neighbor set, not only an equality of distributions.

Source: derived here for Frieze–Karoński
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem star_overlap {n} (r : Fin n) (U : SimpleGraph (Fin n)) :
    overlap (starGraph r) U = Nat.card (U.neighborSet r) := by
  have h : (starGraph r ⊓ U).edgeSet = U.incidenceSet r := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [mem_edgeSet, inf_adj, starGraph_adj, mk'_mem_incidenceSet_iff]
      grind
  unfold overlap
  rw [h]
  exact Nat.card_congr (U.incidenceSetEquivNeighborSet r)

-- Ground the star calculation at the hub. The remaining matrix is a scalar
-- matrix minus the all-ones matrix, including when z is zero.
private lemma rankone {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + vecMulVec (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))).det =
    a ^ (Fintype.card ι) - (Fintype.card ι) * a ^ (Fintype.card ι - 1) := by
  rw [Matrix.det_add_vecMulVec, adjugate_smul, adjugate_one, det_smul]
  simp [smul_mulVec, dotProduct, one_mulVec]
  ring

private lemma star_pgf {n} (hn : 2 ≤ n) (r : V n) (z : ℝ) :
    E (fun T ↦ z ^ overlap (starGraph r) T.val) = z * (1 + (z - 1) / (n : ℝ)) ^ (n - 2) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at hm
  subst n
  let N : ℝ := m + 2
  let a : ℝ := m + 1 + z
  have mat : (K (starGraph r) z).submatrix (Subtype.val : {i : Fin (m + 2) // i ≠ r} → Fin (m +
      2)) (Subtype.val : {i : Fin (m + 2) // i ≠ r} → Fin (m + 2)) = a • 1 + vecMulVec (fun _ ↦
      (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    ext i j
    have hi := i.2
    have hj := j.2
    rw [submatrix_apply, K, Matrix.add_apply, Matrix.smul_apply, lap_entry, lap_entry]
    by_cases e : i = j
    · subst j
      simp [a, deg_top, star_deg, hi, vecMulVec_apply]
      ring
    · have ne := Subtype.val_injective.ne e
      simp [a, ne, e, hi, hj, vecMulVec_apply]
  have card : Fintype.card {j : Fin (m + 2) // j ≠ r} = m + 1 :=
      (Fintype.card_congr (finSuccAboveEquiv r)).symm.trans (Fintype.card_fin _)
  rw [E, weighted_count _ _ r, rootMinor, mat, rankone, card, total hn]
  simp only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_add_one, pow_succ]
  rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
  change (a ^ m * a - (m + 1 : ℝ) * a ^ m) / N ^ m = _
  have e : 1 + (z - 1) / (m + 2 : ℝ) = a / N := by
    dsimp [a, N]
    field_simp
    ring
  rw [e, div_pow]
  unfold a
  ring

private lemma star_poly {n} (hn : 2 ≤ n) (r : V n) :
    poly (starGraph r) = X * pb (fun _ : Fin (n - 2) ↦ (1 : ℝ) / n) := by
  apply Polynomial.funext
  intro z
  rw [eval_poly, star_pgf hn, eval_mul, eval_X]
  congr 1
  simp [pb]
  congr 1
  ring

/-- **Exact star law on at least two labels.** The hub overlap is one plus a
binomial with $n-2$ trials and success probability $1/n$. In particular the zero
atom vanishes, unlike the Poisson law with the same limiting mean.

Source: Frieze–Karoński, [§20.1, (20.2), p. 446](https://www.math.cmu.edu/~af1p/Book.pdf#page=456),
give the shifted binomial degree law by Prüfer coding. Here we weight the hub edges. -/
public theorem star_law {n} (hn : 2 ≤ n) (r : Fin n) :
    overlapMass (starGraph r) 0 = 0 ∧ ∀ j, overlapMass (starGraph r) (j + 1) =
      ((n - 2).choose j : ℝ) * (1 / n : ℝ) ^ j * (1 - 1 / n : ℝ) ^ (n - 2 - j) := by
  simp only [mass_coeff, star_poly hn, coeff_X_mul_zero, coeff_X_mul, pb_coeff,
    poissonBinomialPMF_const]
  simp

private lemma star_second {n} (hn : 2 ≤ n) (r : V n) :
    E (fun T : Tree n ↦ (deg T.val r : ℝ) ^ 2) = ((n - 1 : ℝ) * (5 * n - 6)) / (n : ℝ) ^ 2 := by
  have nz : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  let q : Fin (n - 2) → ℝ := fun _ ↦ (1 : ℝ) / n
  obtain ⟨q0, q1, q2⟩ := derivatives q
  have p := star_poly hn r
  change poly (starGraph r) = X * pb q at p
  have first := (evalD (starGraph r)).1.symm
  have fac := (evalD (starGraph r)).2.symm
  rw [p] at first fac
  unfold oneD twoD at *
  simp only [derivative_mul, derivative_X, one_mul, derivative_add, eval_add, eval_mul, eval_X, q0,
    q1, q2] at first fac
  simp only [q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn,
    Nat.cast_ofNat, star_overlap] at first fac
  have add := lin (fun T : Tree n ↦ (deg T.val r : ℝ) * ((deg T.val r : ℝ) - 1)) (fun T : Tree n ↦
      (deg T.val r : ℝ))
  change E (fun T : Tree n ↦ (deg T.val r : ℝ)) = _ at first
  change E (fun T : Tree n ↦ (deg T.val r : ℝ) * ((deg T.val r : ℝ) - 1)) = _ at fac
  rw [fac, first] at add
  have e (x : ℝ) : x * (x - 1) + x = x ^ 2 := by
    ring
  simp_rw [e] at add
  rw [add]
  field_simp
  ring

private def pois (a : ℝ) (j : ℕ) := Real.exp (-a) * a ^ j / j.factorial

private lemma boundN {n} (hn : 2 ≤ n) (T : Tree n) (k : ℕ) :
    ∑ j ∈ range k, |overlapMass T.val j - pois (μ n) j| ≤ 2 * cost T.val := by
  simp_rw [spectral_law hn]
  have e := sum_range_abs_poissonBinomialPMF_sub_poisson_le (par_range hn T.val) k
  rw [mu_tree hn T.2, (sums T.val).2] at e
  exact e

/-- **Conditional total-variation bound.** The sum of absolute atom differences is
twice total variation. Its bound depends on the template degrees, not just its size.
The Poisson mean on the right comparison is the exact finite mean $2(n-1)/n$.

Source: derived here from the spectral law and the Poisson-binomial bound for
Frieze–Karoński's [§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem template_bound {n} (hn : 2 ≤ n) (T : LabeledTree n) :
    let a := 2 * (n - 1 : ℝ) / n
    ∑' j : ℕ, |overlapMass T.val j - Real.exp (-a) * a ^ j / j.factorial| ≤
      2 * ((∑ i, (Nat.card (T.val.neighborSet i) : ℝ) ^ 2) + 2 * (n - 1 : ℝ)) / (n : ℝ) ^ 2 := by
  have b := Real.tsum_le_of_sum_range_le (fun j ↦ abs_nonneg (overlapMass T.val j - pois
      (μ n) j)) (boundN hn T)
  unfold cost at b
  rw [sum_add_distrib, hand hn T.2] at b
  unfold pois μ deg at b
  simpa only [mul_div_assoc] using b

private lemma sumE {n} {ι : Type*} (s : Finset ι) (f : ι → Tree n → ℝ) :
    E (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, E (f i) := by
  unfold E
  rw [sum_comm, sum_div]

private lemma monoE {n} {f g : Tree n → ℝ} (le : ∀ t, f t ≤ g t) : E f ≤ E g := by
  unfold E
  gcongr
  exact le _

private lemma scaleE {n} (c : ℝ) (f : Tree n → ℝ) : E (fun T ↦ c * f T) = c * E f := by
  unfold E
  rw [← mul_sum, mul_div_assoc]

private def pairCost (n : ℕ) := ((n - 1 : ℝ) * (7 * n - 6)) / (n : ℝ) ^ 3

-- A fixed star samples the degree at its center. Summing this second moment
-- over the labeled centers gives the pair correction.
private lemma cost_mean {n} (hn : 2 ≤ n) : E (fun T : Tree n ↦ cost T.val) = pairCost n := by
  have row (T : Tree n) : cost T.val = 1 / (n : ℝ) ^ 2 * ((∑ i, (deg T.val i : ℝ) ^ 2) + 2 *
      (n - 1 : ℝ)) := by
    unfold cost
    rw [sum_add_distrib, hand hn T.2]
    ring
  simp_rw [row]
  rw [scaleE, lin, sumE, constE hn]
  simp_rw [star_second hn]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold pairCost
  have N : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  ring

/-- **Two independent uniform trees.** Average the conditional overlap mass over an
independent uniform template. This counts ordered pairs of labeled trees.

Source: two independent draws from Frieze–Karoński's
[§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455); overlap law derived here. -/
public def pairMass (n j : ℕ) := average (fun T : LabeledTree n ↦ overlapMass T.val j)

private lemma pair_sum {n} (hn : 2 ≤ n) (k : ℕ) :
    ∑ j ∈ range k, |pairMass n j - pois (μ n) j| ≤ 2 * pairCost n := by
  have row (j) : |pairMass n j - pois (μ n) j| ≤ E (fun T : Tree n ↦ |overlapMass T.val j - pois
      (μ n) j|) := by
    let a := pois (μ n) j
    have eq : pairMass n j - a = E (fun T : Tree n ↦ overlapMass T.val j - a) := by
      change E _ - a = _
      simp_rw [sub_eq_add_neg, lin, constE hn]
    rw [eq]
    unfold E
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Tree n)): (0 : ℝ) ≤ _)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
  apply (sum_le_sum (fun j _ ↦ row j)).trans
  rw [← sumE, ← cost_mean hn, ← scaleE]
  exact monoE (fun t ↦ boundN hn t k)

/-- **Pair overlap is close to Poisson at its exact mean.** Half this absolute-mass
sum is the total variation distance. The bound tends to zero at rate $1/n$.

Source: the bound and constant are derived here for the uniform labeled-tree model in
Frieze–Karoński [§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem pair_bound {n : ℕ} (hn : 2 ≤ n) :
    let a := 2 * (n - 1 : ℝ) / n
    ∑' j : ℕ, |pairMass n j - Real.exp (-a) * a ^ j / j.factorial| ≤
      2 * ((n - 1 : ℝ) * (7 * n - 6)) / (n : ℝ) ^ 3 := by
  have h := Real.tsum_le_of_sum_range_le (fun j ↦ abs_nonneg (pairMass n j - pois
      (μ n) j)) (pair_sum hn)
  unfold pairCost pois μ at h
  simpa only [mul_div_assoc] using h

/-- **Exact first two moments for independent trees.** The conditional mean is the
same for every template. Hence averaging the conditional variance gives the variance
of the overlap (with no extra variance of conditional means).

Source: derived here for Frieze–Karoński's
[§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem pair_moments {n : ℕ} (hn : 2 ≤ n) :
    let a := 2 * (n - 1 : ℝ) / n
    average (fun T : LabeledTree n ↦ average (fun U : LabeledTree n ↦ (overlap T.val U.val : ℝ))) =
        a ∧
      average (fun T : LabeledTree n ↦ average (fun U : LabeledTree n ↦
        ((overlap T.val U.val : ℝ) - a) ^ 2)) =
          (n - 1 : ℝ) * (n - 2) * (2 * n - 3) / (n : ℝ) ^ 3 := by
  intro a
  have ex (T : Tree n) := tree_moments hn T.val T.2
  constructor
  · simp_rw [fun T ↦ (ex T).1]
    exact constE hn _
  · have eq (T : Tree n) : average (fun U : Tree n ↦ ((overlap T.val U.val : ℝ) - a) ^ 2) = μ n +
        (-1) * cost T.val := by
      change E _ = _
      rw [show a = μ n from rfl, varE hn T.val _ (mu_tree hn T.2).symm, (sums T.val).2]
      unfold cost
      ring
    simp_rw [eq]
    change E _ = _
    rw [lin, constE hn, scaleE, cost_mean hn]
    unfold μ pairCost
    have nz : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring

private lemma mu_lim : Tendsto μ atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 :=
      ℝ) |>.const_mul 2)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold μ
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

private lemma pois_lim {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) (j) :
    Tendsto (fun n ↦ pois (f n) j) atTop (𝓝 (pois a j)) :=
    ((Real.continuous_exp.continuousAt.tendsto.comp h.neg).mul (h.pow j)).div_const _

private lemma atom_lim {f rate : ℕ → ℝ} {a : ℝ} (hl : Tendsto rate atTop (𝓝 a)) (j) {b : ℕ →
    ℝ} (hb : Tendsto b atTop (𝓝 0)) (le :
    ∀ᶠ n in atTop, |f n - pois (rate n) j| ≤ b n) : Tendsto f atTop (𝓝 (pois a j)) := by
  have z : Tendsto (fun n ↦ f n - pois (rate n) j) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall (fun _ ↦
      abs_nonneg _)) le hb)
  simpa using z.add (pois_lim hl j)

private lemma single_bound (a : ℕ → ℝ) (j : ℕ) : |a j| ≤ ∑ k ∈ range (j + 1), |a k| :=
    single_le_sum (f := fun k ↦ |a k|) (fun _ _ ↦ abs_nonneg _) (mem_range.mpr (Nat.lt_succ_self j))

/-- **Poisson(2) limit for two independent trees.** The count has the displayed
limiting atom at every fixed nonnegative integer.

Source: derived here for Frieze–Karoński
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem pair_limit (j : ℕ) :
    Tendsto (fun n ↦ pairMass n j) atTop (𝓝 (Real.exp (-2) * (2 : ℝ) ^ j / j.factorial)) := by
  refine atom_lim mu_lim j (b := fun n ↦ 2 * pairCost n) ?_ ?_
  · have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have lim := (((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul ((tendsto_const_nhds (x :=
        (7 : ℝ))).sub (h.const_mul 6))).mul h
    norm_num at lim
    have z := lim.const_mul 2
    norm_num at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold pairCost
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (single_bound (fun k ↦ pairMass n k - pois (μ n) k) j).trans (pair_sum hn _)

/-- **Exact generating function and parameter bounds.** The determinant form, or
its eigenvalue factorization, holds on at least two labels for every real $z$, even zero.

Source: derived here from the weighted matrix-tree theorem for Frieze–Karoński's
[§20.1 uniform-tree model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem generating_function {n} (hn : 2 ≤ n) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (z : ℝ) :
    average (fun T : LabeledTree n ↦ z ^ overlap H T.val) =
        (1 + ((z - 1) / (n : ℝ)) • H.lapMatrix ℝ).det ∧
      average (fun T : LabeledTree n ↦ z ^ overlap H T.val) = ∏ i, (1 + (z - 1) * parameters H i) ∧
      ∀ i, parameters H i ∈ Set.Icc (0 : ℝ) 1 := by
  have mat : lap H = H.lapMatrix ℝ := by
    ext i j
    rw [lap_entry]
    simp [lapMatrix, degMatrix, adjMatrix_apply, diagonal_apply, degree_eq]
  exact ⟨(full_det hn H z).trans (by rw [mat]), pgf hn H z, par_range hn H⟩

/-- **Diffuse tree templates.** If maximum degree divided by the vertex count tends
to zero, the common-edge count against a uniform labeled tree tends at each fixed
atom to Poisson with mean two. Only eventual treehood is needed.

Source: derived here for the uniform Cayley model of Frieze–Karoński,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem template_limit (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (trees : ∀ᶠ n in atTop, (G n).IsTree)
    (small : Tendsto (fun n : ℕ ↦ ((G n).maxDegree : ℝ) / n) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n ↦ overlapMass (G n) j) atTop
      (𝓝 (Real.exp (-2) * (2 : ℝ) ^ j / j.factorial)) := by
  let d (n : ℕ) := ((G n).maxDegree : ℝ)
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have lim := (mu_lim.mul (small.add inv)).const_mul 2
  norm_num at lim
  apply atom_lim mu_lim j (b := fun n ↦ 2 * (μ n * (d n / n + 1 / n))) (by simpa [d, one_div] using
      lim)
  filter_upwards [trees, eventually_ge_atTop 2] with n tree hn
  apply ((single_bound (fun k ↦ overlapMass (G n) k - pois (μ n) k) j).trans (boundN hn ⟨G n,
      tree⟩ _)).trans
  have deg_le (i : V n) : (deg (G n) i : ℝ) ≤ d n := by
    rw [← degree_eq]
    unfold d
    exact_mod_cast (G n).degree_le_maxDegree i
  have sum := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (deg_le i)
      (Nat.cast_nonneg (deg (G n) i)))
  simp_rw [← sq] at sum
  rw [← sum_mul, hand hn tree] at sum
  unfold cost μ
  rw [sum_add_distrib, hand hn tree]
  have N : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  field_simp
  nlinarith only [sum]

/-- **The hub exception persists in the limit.** After subtracting one from star
overlap, the fixed atoms tend to Poisson with mean one. In particular the star
sequence does not have the Poisson(2) overlap law.

Source: Frieze–Karoński,
[§20.1, after (20.2), p. 446](https://www.math.cmu.edu/~af1p/Book.pdf#page=456),
give the Poisson limit for degree minus one; the unshifted overlap equals the degree. -/
public theorem star_limit (r : (m : ℕ) → Fin (m + 2)) (j : ℕ) :
    Tendsto (fun m : ℕ ↦ overlapMass (starGraph (r m)) (j + 1)) atTop
      (𝓝 (Real.exp (-1) / (j.factorial : ℝ))) := by
  let q (m : ℕ) := fun _ : Fin m ↦ (1 : ℝ) / (m + 2)
  let rate (m : ℕ) := (m : ℝ) / (m + 2)
  have I : Tendsto (fun m : ℕ ↦ (m + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have rateLim : Tendsto rate atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x := (1 : ℝ))).sub (I.const_mul 2)
    norm_num at z
    apply z.congr'
    filter_upwards with n
    unfold rate
    field_simp
    ring
  change Tendsto _ _ _
  have lim : Tendsto (fun m : ℕ ↦ overlapMass (starGraph (r m)) (j + 1)) atTop (𝓝 (pois 1 j)) := by
    apply atom_lim rateLim j (b := fun m ↦ 2 * (rate m * (m + 2 : ℝ)⁻¹))
      (by simpa using (rateLim.mul I).const_mul 2)
    filter_upwards with m
    have a := single_bound (fun k ↦ poissonBinomialPMF (q m) k - pois (rate m) k) j
    have inI (i : Fin m) : q m i ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [q]
      constructor
      · positivity
      · apply (div_le_one (by positivity)).mpr
        have := Nat.cast_nonneg (α := ℝ) m
        linarith
    have b := sum_range_abs_poissonBinomialPMF_sub_poisson_le inI (j + 1)
    have h : ∑ i, q m i = rate m := by
      simp [q, rate, div_eq_mul_inv]
    rw [h] at b
    have u := a.trans b
    have e := (star_law (n := m + 2) (by omega) (r m)).2 j
    rw [e]
    simpa [q, pois, rate, poissonBinomialPMF_const, div_eq_mul_inv, mul_pow, pow_two, mul_assoc,
        mul_comm, mul_left_comm] using u
  simpa [pois] using lim

/-- **Uniform counting over any verified enumeration.** A bijection onto all labeled
trees can be used to compute either a conditional mass or the two-tree mixture.

Source: derived here from Frieze–Karoński's
[§20.1 sampling law](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem enumeration {n} {ι : Type*} [Fintype ι] (e : ι ≃ LabeledTree n)
    (H : SimpleGraph (Fin n)) (k : ℕ) :
    overlapMass H k = ((univ.filter fun i : ι ↦ overlap H (e i).val = k).card : ℝ) /
        Fintype.card ι ∧
    pairMass n k = ((univ.filter fun x : ι × ι ↦ overlap (e x.1).val (e x.2).val = k).card : ℝ) /
        (Fintype.card ι : ℝ) ^ 2 := by
  classical
  have eq (H : SimpleGraph (Fin n)) : overlapMass H k = ((univ.filter fun i : ι ↦
      overlap H (e i).val = k).card : ℝ) / Fintype.card ι := by
    unfold overlapMass E
    rw [← Equiv.sum_comp e, ← Fintype.card_congr e]
    simp
  refine ⟨eq H, ?_⟩
  unfold pairMass average E
  rw [← Equiv.sum_comp e, ← Fintype.card_congr e]
  simp_rw [eq]
  rw [← sum_div, div_div, ← sq]
  congr 1
  rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp

end MathlibExt.Combinatorics.CayleyTreeEdgeOverlap
