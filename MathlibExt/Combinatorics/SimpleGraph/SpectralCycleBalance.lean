/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral balance of a positively weighted signed graph

The matrices are inputs, not a second signing or lift API. The sign on an unordered
edge is `true` for negative, as in `SignedCycleBalance`. Off-edge signs are immaterial.
The trace test adds the weights of odd-negative walks; the extremal-eigenvalue test
uses a sum of squared differences and needs connectedness. Balance here means Harary cycle
balance, not net-balance (constant positive degree minus negative degree).
-/
namespace SimpleGraph.SpectralBalance
open Matrix Finset
variable {V : Type*} {G : SimpleGraph V} {W A : Matrix V V ℝ} {σ : Sym2 V → Bool}

/-- **Unsigned and signed weighted adjacency matrices.** On every edge the unsigned
matrix has a strictly positive symmetric weight. The signed entry is that weight or
its negative, according to the unordered edge's Boolean sign. Both matrices are zero
off the edges, including the diagonal. No weights on nonedges are used.

Source: Hameed, Shijin, Soorya, Germina and Zaslavsky, [*Signed Distance in Signed Graphs*, §2, pp. 4–5, Theorem 2.4](https://arxiv.org/pdf/2005.06202v2#page=5), restating B. D. Acharya's positive-weight criterion. -/
public structure Represents (G : SimpleGraph V) (σ : Sym2 V → Bool)
    (W A : Matrix V V ℝ) : Prop where
  symmetric : W.IsSymm
  positive : ∀ ⦃i j⦄, G.Adj i j → 0 < W i j
  off : ∀ ⦃i j⦄, ¬G.Adj i j → W i j = 0
  signed : ∀ i j, A i j = if σ s(i, j) then -W i j else W i j

/-- **Weight of an ordered walk.** Multiply the entries along the walk, with repetition
and in traversal order. The empty walk has weight one.

Source: Zaslavsky,
[§I.E, p. 3, and §II.B, Theorem II.1, p. 7](https://arxiv.org/pdf/1303.3083#page=7), takes the
sign of a walk to be the product of its edge signs. This definition multiplies arbitrary matrix
entries in traversal order. -/
@[expose] public def walkMass {R : Type*} [Monoid R] (B : Matrix V V R) {i j : V} : G.Walk i j → R
  | .nil => 1
  | @SimpleGraph.Walk.cons _ _ x y _ _ q => B x y * walkMass B q

private abbrev Paths (G : SimpleGraph V) (k : ℕ) (i j : V) := {p : G.Walk i j // p.length = k}
private def splitFirst (G : SimpleGraph V) (k : ℕ) (i j : V) :
    Paths G (k + 1) i j ≃ (Σ v : G.neighborSet i, Paths G k v.val j) where
  toFun := by rintro ⟨p, h⟩; cases p with
              | nil => simp at h
              | cons e q => exact ⟨⟨_, e⟩, ⟨q, by simpa using h⟩⟩
  invFun p := ⟨.cons p.1.prop p.2.val, by change p.2.val.length + 1 = k + 1; rw [p.2.prop]⟩
  left_inv := by rintro ⟨p, eq⟩; cases p with | nil => simp at eq | cons _ _ => rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private lemma positive_mass (h : Represents G σ W A) {i j : V} (p : G.Walk i j) :
    0 < walkMass W p := by
  induction p with | nil => exact zero_lt_one | cons e _ ih => exact mul_pos (h.positive e) ih
private lemma signed_mass (h : Represents G σ W A) {i j : V} (p : G.Walk i j) :
    walkMass A p = if Even (p.edges.countP σ) then walkMass W p else -walkMass W p := by
  induction p with
  | nil => simp [walkMass]
  | @cons i u j e q ih =>
    simp only [walkMass, Walk.edges_cons, List.countP_cons, h.signed i u, ih]
    cases sign : σ s(i, u) <;> by_cases even : Even (q.edges.countP σ) <;>
      simp [even, Nat.even_add_one]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
private lemma walk_expansion {R : Type*} [Semiring R] (B : Matrix V V R)
    (off : ∀ ⦃i j⦄, ¬G.Adj i j → B i j = 0) (k : ℕ) (i j : V) :
    (B ^ k) i j = ∑ p : Paths G k i j, walkMass B p.val := by
  classical
  induction k generalizing i j with
  | zero =>
    rw [pow_zero]; by_cases eq : i = j
    · subst j; let p : Paths G 0 i i := ⟨.nil, rfl⟩
      have same (q : Paths G 0 i i) : q = p :=
        Subtype.ext (Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp q.prop))
      rw [Fintype.sum_eq_single p (fun q ne => (ne (same q)).elim), Matrix.one_apply_eq]; rfl
    · have : IsEmpty (Paths G 0 i j) := ⟨fun q => eq (q.val.eq_of_length_eq_zero q.prop)⟩
      simp [eq]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply,
      ← (splitFirst G k i j).symm.sum_comp (fun p => walkMass B p.val),
      Fintype.sum_sigma]
    change ∑ v, B i v * (B ^ k) v j =
      ∑ v : G.neighborSet i, ∑ p : Paths G k v.val j, B i v.val * walkMass B p.val
    simp_rw [← mul_sum, ← ih]
    let f (v : V) := B i v * (B ^ k) v j
    calc ∑ v, f v = ∑ v ∈ (G.neighborSet i).toFinset, f v := by
           symm; apply sum_subset (subset_univ _)
           intro v _ hv; have no : ¬ G.Adj i v := by simpa using hv
           simp [f, off no]
         _ = _ := Finset.sum_toFinset_eq_subtype _ f

/-- **Signed walk deficit formula.** Subtracting the signed $k$-step entry from the
unsigned one gives twice the total unsigned weight of walks of length $k$ with an odd
number of negative edges. This is entrywise, counts backtracking and repetitions, and
also holds at $k=0$.

Source: Zaslavsky, *Matrices in the Theory of Signed Simple Graphs*,
[§II.B, Theorem II.1, p. 7](https://arxiv.org/pdf/1303.3083#page=7): with unit weights a signed
matrix entry of a power counts positive walks minus negative walks. Here each walk contributes
the product of its edge weights. This entrywise formula gives a trace proof of the weighted
balance criterion. -/
public theorem walk_deficit (h : Represents G σ W A) (k : ℕ) (u v : V) :
    (W ^ k) u v - (A ^ k) u v = 2 * ∑ p : {p : G.Walk u v // p.length = k},
      if Even (p.val.edges.countP σ) then 0 else walkMass W p.val := by
  classical
  have off ⦃i j⦄ (e : ¬G.Adj i j) : A i j = 0 := by simp [h.signed, h.off e]
  rw [walk_expansion W h.off, walk_expansion A off, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl; intro p _; rw [signed_mass h]; split_ifs <;> ring

omit [DecidableRel G.Adj]

private abbrev ColorableSign (G : SimpleGraph V) (σ : Sym2 V → Bool) :=
  ∃ side : V → Bool, ∀ ⦃i j⦄, G.Adj i j → σ s(i, j) = (side i ^^ side j)
private def polar (b : Bool) : ℝ := if b then -1 else 1
private lemma switch_matrix (h : Represents G σ W A) {side : V → Bool}
    (hs : ∀ ⦃i j⦄, G.Adj i j → σ s(i, j) = (side i ^^ side j)) :
    A = diagonal (polar ∘ side) * W * diagonal (polar ∘ side) := by
  ext i j; rw [mul_diagonal, diagonal_mul, h.signed]; by_cases e : G.Adj i j
  · rw [hs e]; cases a : side i <;> cases b : side j <;> simp [polar, a, b]
  · simp [h.off e]
private lemma invol (side : V → Bool) :
    diagonal (polar ∘ side) * diagonal (polar ∘ side) = (1 : Matrix V V ℝ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  cases h : side i <;> simp [polar, h]

/-- **Diagonal switching certificate.** A balanced sign assignment transforms its
unsigned weighted adjacency into its signed adjacency by conjugation with a diagonal
matrix with entries $\pm1$. Conversely, for positive edge weights, such a certificate
recovers the Boolean edge signs. The diagonal matrix is its own inverse.

Source: Zaslavsky,
[§II.D, Proposition II.3, p. 7; §II.E, Propositions II.5–II.6, p. 8](https://arxiv.org/pdf/1303.3083#page=7),
gives diagonal conjugation for switching, its invariance of the spectrum, and Acharya’s
criterion for unit weights. Here the same conjugation preserves the magnitudes of all edge
weights. -/
public theorem diagonal_switch (h : Represents G σ W A) (side : V → Bool) :
    (∀ ⦃i j⦄, G.Adj i j → σ s(i, j) = (side i ^^ side j)) ↔
      let D : Matrix V V ℝ := diagonal (fun i => if side i then -1 else 1); A = D * W * D := by
  constructor
  · exact switch_matrix h
  · intro eq i j e; have ent := congrFun (congrFun eq i) j
    rw [mul_diagonal, diagonal_mul, h.signed] at ent; have pos := h.positive e
    cases p : side i <;> cases q : side j <;> cases z : σ s(i, j) <;>
      simp [p, q, z] at ent <;> first | rfl | exfalso; linarith

private lemma trace_from_charpoly {B C : Matrix V V ℝ} (eq : B.charpoly = C.charpoly) (k : ℕ) :
    (B ^ k).trace = (C ^ k).trace := by
  have moments (M : Matrix V V ℝ) := LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow ℂ M.toLin' k
  have roots (M : Matrix V V ℝ) :
      ((M.charpoly.map (algebraMap ℝ ℂ)).roots.map (fun x => x ^ k)).sum = ((M ^ k).trace : ℂ) := by
    have h := moments M; rw [Matrix.charpoly_toLin'] at h
    have pw : M.toLin' ^ k = (M ^ k).toLin' := (map_pow Matrix.toLinAlgEquiv' M k).symm
    rw [pw, Matrix.trace_toLin'_eq] at h; exact h
  exact_mod_cast (show ((B ^ k).trace : ℂ) = ((C ^ k).trace : ℂ) by rw [← roots B, ← roots C, eq])

omit [Fintype V] [DecidableEq V] in
private lemma nonneg_term (h : Represents G σ W A) {i j : V} (p : G.Walk i j) :
    0 ≤ (if Even (p.edges.countP σ) then 0 else walkMass W p) := by
  split_ifs
  · exact le_rfl
  · exact (positive_mass h p).le

/-- **Equality test at one trace moment.** Assume strictly positive weight on every host edge.
The unsigned trace dominates the signed trace. Equality at order $k$ holds exactly when every
closed walk of length $k$, starting at any vertex, has positive sign: negative witnesses have
strictly positive unsigned weight and cannot cancel.

Source: Estrada and Benzi,
[§II, (1)–(4), p. 042802-2](https://strathprints.strath.ac.uk/68212/1/Estrada_Benzi_PRE_2014_a_walk_based_measure_of_balance_in_signed_networks_detecting_a_lack_of_balance.pdf#page=2),
compare positive and negative closed walks on unit-weight signed networks, weighting lengths by
inverse factorials. Here each trace tests a single length and each walk carries the product of
its edge weights. -/
public theorem trace_moment (h : Represents G σ W A) (k : ℕ) :
    (A ^ k).trace ≤ (W ^ k).trace ∧ ((A ^ k).trace = (W ^ k).trace ↔
      ∀ i (p : G.Walk i i), p.length = k → Even (p.edges.countP σ)) := by
  classical
  let excess (i : V) := (W ^ k) i i - (A ^ k) i i
  have nn (i) : 0 ≤ excess i := by
    rw [show excess i = _ from walk_deficit h k i i]
    exact mul_nonneg (by norm_num) (sum_nonneg fun p _ => nonneg_term h p.val)
  have tot : (W ^ k).trace - (A ^ k).trace = ∑ i, excess i := (sum_sub_distrib ..).symm
  have bd := sum_nonneg (s := univ) (fun i _ => nn i)
  refine ⟨by linarith, ⟨?_, ?_⟩⟩
  · intro eq i p len; have zi := single_le_sum (f := excess) (fun j _ => nn j) (mem_univ i)
    rw [← tot, eq, sub_self] at zi
    have empty :
        ∑ q : Paths G k i i, (if Even (q.val.edges.countP σ) then 0 else walkMass W q.val) = 0 := by
      have h0 := le_antisymm zi (nn i); change (W ^ k) i i - (A ^ k) i i = 0 at h0
      rw [walk_deficit h] at h0; linarith
    have val := (sum_eq_zero_iff_of_nonneg
      (fun (q : Paths G k i i) _ => nonneg_term h q.val)).mp empty
      ⟨p, len⟩ (mem_univ _)
    by_contra neg; simp [neg, (positive_mass h p).ne'] at val
  · intro all; have z (i : V) : excess i = 0 := by
      change (W ^ k) i i - (A ^ k) i i = 0; rw [walk_deficit h]
      simp [fun (p : Paths G k i i) => all i p.val p.prop]
    simp [z] at tot; linarith

/-- **Acharya's weighted spectral criterion.** Let a finite simple graph have strictly positive
weight on every host edge. The signed and unsigned adjacency matrices have the same characteristic
polynomial exactly when some vertex bipartition has the negative edges as its crossing edges.
Equivalently, it suffices to compare traces of powers through the number of vertices. The graph
may have several components or isolated vertices; neither connectivity nor regularity is needed.

Source: B. D. Acharya (1980), *Spectral criterion for cycle balance in networks*, Theorem 1 and
Corollary 1.1, as restated by Hameed, Shijin, Soorya, Germina and Zaslavsky,
[Theorem 2.4 and Corollary 2.5, pp. 5–6](https://arxiv.org/pdf/2005.06202v2#page=5): Theorem 2.4
gives the positive-weight result and Corollary 2.5 its unit-weight specialization. See also
Zaslavsky, [§II.E, Propositions II.5–II.6, p. 8](https://arxiv.org/pdf/1303.3083#page=8), for
switching invariance and the unit-weight criterion. -/
public theorem acharya (h : Represents G σ W A) :
    (A.charpoly = W.charpoly ↔
      ∃ side : V → Bool, ∀ ⦃i j⦄, G.Adj i j → σ s(i, j) = (side i ^^ side j)) ∧
    (A.charpoly = W.charpoly ↔ ∀ k ≤ Fintype.card V, (A ^ k).trace = (W ^ k).trace) := by
  classical
  have switch (b : ColorableSign G σ) : A.charpoly = W.charpoly := by
    obtain ⟨side, eq⟩ := b
    rw [switch_matrix h eq, charpoly_mul_comm, ← Matrix.mul_assoc, invol side, one_mul]
  have test (small : ∀ k ≤ Fintype.card V, (A ^ k).trace = (W ^ k).trace) : ColorableSign G σ := by
    apply (G.exists_side_iff_forall_isCycle_even σ).mpr; intro i c cyc
    exact ((trace_moment h _).2.mp (small c.length (by
      simpa [Nat.card_eq_fintype_card] using cyc.length_le_natCard))) i c rfl
  have forward (eq : A.charpoly = W.charpoly) :
      ∀ k ≤ Fintype.card V, (A ^ k).trace = (W ^ k).trace :=
    fun k _ => trace_from_charpoly eq k
  exact ⟨⟨fun eq => test (forward eq), switch⟩, ⟨forward, fun sm => switch (test sm)⟩⟩

/-- **A bounded negative cycle witnesses spectral inequality.** Assume strictly positive weight
on every host edge. Unequal characteristic polynomials force a simple negative cycle of length
at most the vertex count, with a strictly smaller signed trace at that length. Conversely any
negative cycle forces strict inequality at its length, even in a disconnected graph.

Source: Hameed et al.,
[Theorem 2.4 and its proof, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5), use a negative
cycle in their proof of Acharya’s positive-weight criterion. Here the witness gives a strict
inequality of traces at its length. -/
public theorem cycle_witness (h : Represents G σ W A) : A.charpoly ≠ W.charpoly ↔
    ∃ (i : V) (p : G.Walk i i), p.IsCycle ∧ ¬Even (p.edges.countP σ) ∧
      p.length ≤ Fintype.card V ∧ (A ^ p.length).trace < (W ^ p.length).trace := by
  classical
  constructor
  · intro ne; have nb := fun ok => ne ((acharya h).1.mpr ok)
    rw [G.exists_side_iff_forall_isCycle_even σ] at nb
    change ¬ (∀ (v : V) (p : G.Walk v v), p.IsCycle → Even (p.edges.countP σ)) at nb
    push Not at nb
    obtain ⟨i, p, cyc, odd⟩ := nb; have neg := Nat.not_even_iff_odd.mpr odd
    exact ⟨i, p, cyc, neg, by simpa [Nat.card_eq_fintype_card] using cyc.length_le_natCard,
      lt_of_le_of_ne (trace_moment h _).1 (fun eq => neg ((trace_moment h _).2.mp eq i p rfl))⟩
  · rintro ⟨i, p, _, _, _, lt⟩ eq; exact lt.ne (trace_from_charpoly eq _)

omit [Fintype V] [DecidableEq V] in
private lemma nonneg_entry (h : Represents G σ W A) (i j : V) : 0 ≤ W i j := by
  by_cases e : G.Adj i j
  · exact (h.positive e).le
  · rw [h.off e]
private lemma eigen_root (B : Matrix V V ℝ) (r : ℝ) :
    B.charpoly.IsRoot r ↔ ∃ x : V → ℝ, x ≠ 0 ∧ B *ᵥ x = r • x := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]; constructor
  · intro h; obtain ⟨v, hv⟩ := h.exists_hasEigenvector; exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v, ne, eq⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr eq, ne⟩

omit [DecidableEq V] in
/-- **Signed Perron energy identity.** If $Wv=rv$, write the trial vector as $x_i=v_i y_i$.
Then $2(r\sum_i x_i^2 - x^\top A x)$ is the sum of $W_{ij}v_i v_j(y_i-s_{ij}y_j)^2$
over ordered pairs. With a positive Perron vector all terms are nonnegative. The factor of two
accounts for the two directions of each undirected edge.

Source: Stanić,
[§2, (2.1) and Lemma 2.1, p. 105](https://amc-journal.eu/index.php/amc/article/download/1740/1371#page=3),
gives the Rayleigh bound and its equality case for the algebraically largest eigenvalue of a
connected unweighted signed graph. Hameed, Shijin, Soorya, Germina and Zaslavsky,
[Theorem 2.6 and Corollary 2.7, p. 6](https://arxiv.org/pdf/2005.06202v2#page=6), restate the
criterion and extend it to positive edge weights. The explicit weighted sum of squared
differences is the certificate proved here. -/
public theorem perron_energy (h : Represents G σ W A) (r : ℝ) (v y : V → ℝ) (eig : W *ᵥ v = r • v) :
    let x (i : V) := v i * y i
    2 * (r * (∑ i, x i ^ 2) - (x ⬝ᵥ (A *ᵥ x))) = ∑ i, ∑ j,
      W i j * v i * v j * (y i - (if σ s(i, j) then -1 else 1) * y j) ^ 2 := by
  intro x
  let c (i j : V) := W i j * v i * v j
  have sym (i j : V) : c i j = c j i := by unfold c; rw [h.symmetric.apply i j]; ring
  have row (i : V) : (∑ j, c i j * y i ^ 2) = r * x i ^ 2 := by
    have e := congrFun eig i; change (∑ j, W i j * v j) = r * v i at e
    calc _ = (∑ j, W i j * v j) * (v i * y i ^ 2) := by
              rw [sum_mul]; apply sum_congr rfl; intro j _; dsimp [c]; ring
         _ = _ := by rw [e]; dsimp [x]; ring
  have col : (∑ i, ∑ j, c i j * y j ^ 2) = ∑ i, r * x i ^ 2 := by
    rw [sum_comm]; apply sum_congr rfl; intro i _; rw [← row]
    apply sum_congr rfl; intro j _; rw [sym j i]
  have cross : x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, A i j * x i * x j := by
    simp only [Matrix.mulVec, dotProduct, mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  have expand (i j : V) : W i j * v i * v j * (y i - (if σ s(i, j) then -1 else 1) * y j) ^ 2 =
      c i j * y i ^ 2 + c i j * y j ^ 2 - 2 * (A i j * x i * x j) := by
    rw [h.signed]; dsimp [c, x]; split_ifs <;> ring
  simp_rw [expand]; simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, row, col, ← cross]; ring

omit [DecidableEq V] in
private lemma pos_norm {x : V → ℝ} (ne : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  apply sum_pos_iff_of_nonneg (fun i _ => sq_nonneg (x i)) |>.mpr
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne; exact ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

-- Put the eigenvector into the positive Perron coordinates. Equality of the gap forces
-- every edge difference to vanish; a nonzero value then propagates across the component.
private lemma max_test (h : Represents G σ W A) (conn : G.Connected) {r : ℝ} {v : V → ℝ}
    (pos : ∀ i, 0 < v i)
    (eig : W *ᵥ v = r • v) {s : ℝ} (root : A.charpoly.IsRoot s) :
    s ≤ r ∧ (s = r → ColorableSign G σ) := by
  classical
  obtain ⟨x, ne, ax⟩ := (eigen_root A s).mp root
  let y (i : V) := x i / v i
  have lift (i) : v i * y i = x i := by dsimp [y]; field_simp [(pos i).ne']
  have e := perron_energy h r v y eig; dsimp only at e; simp_rw [lift] at e
  rw [ax] at e
  have dot : x ⬝ᵥ (s • x) = s * ∑ i, x i ^ 2 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl; intro i _; ring
  rw [dot] at e
  let cost (i j : V) := W i j * v i * v j * (y i - (if σ s(i, j) then -1 else 1) * y j) ^ 2
  have nn (i j : V) : 0 ≤ cost i j :=
    mul_nonneg (mul_nonneg (mul_nonneg (nonneg_entry h ..) (pos i).le)
      (pos j).le) (sq_nonneg _)
  change 2 * (r * (∑ i, x i ^ 2) - s * (∑ i, x i ^ 2)) = ∑ i, ∑ j, cost i j at e
  have m := pos_norm ne
  have n : 0 ≤ ∑ i, ∑ j, cost i j := sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j
  refine ⟨by by_contra! bad; nlinarith [mul_pos (sub_pos.mpr bad) m], ?_⟩
  rintro rfl; have zero : (∑ i, ∑ j, cost i j) = 0 := by linarith
  have row := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)).mp zero
  have along {i j : V} (edge : G.Adj i j) : y i = (if σ s(i, j) then -1 else 1) * y j := by
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp (row i (mem_univ _)) j (mem_univ _)
    have weight := mul_pos (mul_pos (h.positive edge) (pos i)) (pos j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left weight.ne'))
  obtain ⟨a, ha⟩ := Function.ne_iff.mp ne
  have start : y a ≠ 0 := div_ne_zero ha (pos a).ne'
  have propagate {i j : V} (p : G.Walk i j) : y i ≠ 0 → y j ≠ 0 := by
    induction p with
    | nil => exact id
    | cons edge _ ih => intro z; apply ih; intro eq; apply z; rw [along edge, eq, mul_zero]
  have nowhere (i : V) := propagate (conn a i).some start
  refine ⟨fun i => decide (y i < 0), fun {i j} edge => ?_⟩
  have step := along edge; have hi := nowhere i; have hj := nowhere j
  cases sign : σ s(i, j) <;> rw [sign] at step <;>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at step <;>
    by_cases p : y i < 0 <;> by_cases q : y j < 0 <;>
    simp only [p, q, decide_true, decide_false, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true]
  all_goals rcases lt_or_gt_of_ne hj with hj | hj <;> exfalso <;> linarith

omit [DecidableEq V] in
private lemma has_perron (h : Represents G σ W A) (conn : G.Connected) :
    ∃ (r : ℝ) (v : V → ℝ), (∀ i, 0 < v i) ∧ W *ᵥ v = r • v := by
  have : Nonempty V := conn.nonempty
  classical
  cases subsingleton_or_nontrivial V with
  | inl sub =>
    have z : W = 0 := by ext i j; exact h.off (by rw [Subsingleton.elim i j]; simp)
    exact ⟨0, fun _ => 1, fun _ => zero_lt_one, by simp [z]⟩
  | inr nontriv =>
    have ir : W.IsIrreducible := by
      apply (Matrix.isIrreducible_iff_exists_pow_pos (nonneg_entry h)).mpr; intro i j
      obtain ⟨p, long⟩ : ∃ p : G.Walk i j, 0 < p.length := by
        by_cases eq : i = j
        · subst j; obtain ⟨v, e⟩ := conn.preconnected.exists_adj_of_nontrivial i
          exact ⟨.cons e (.cons e.symm .nil), by simp⟩
        · obtain ⟨p⟩ := conn i j
          exact ⟨p, Nat.pos_of_ne_zero (fun z => eq (p.eq_of_length_eq_zero z))⟩
      refine ⟨p.length, long, ?_⟩; rw [walk_expansion W h.off]
      exact (sum_pos_iff_of_nonneg (fun q _ => (positive_mass h q.val).le)).mpr
        ⟨⟨p, rfl⟩, mem_univ _, positive_mass h p⟩
    obtain ⟨r, v, _, pos, eig, _⟩ := ir.perron_frobenius; exact ⟨r, v, pos, eig⟩

/-- **Largest-eigenvalue test for signed balance.** On a connected nonempty positively
weighted graph, take the largest real root of the unsigned adjacency characteristic
polynomial. All signed eigenvalues are at most this root, and it is a signed eigenvalue
exactly in the balanced case. The test concerns the algebraically largest eigenvalue,
not the maximum absolute value. It includes the single-vertex case.

Source: Stanić,
[§2, (2.1) and Lemma 2.1, p. 105](https://amc-journal.eu/index.php/amc/article/download/1740/1371#page=3),
gives the Rayleigh bound and its equality case for the algebraically largest eigenvalue of a
connected unweighted signed graph. Hameed, Shijin, Soorya, Germina and Zaslavsky,
[Theorem 2.6 and Corollary 2.7, p. 6](https://arxiv.org/pdf/2005.06202v2#page=6), restate the
criterion and extend it to positive edge weights. -/
public theorem perron_criterion (h : Represents G σ W A) (conn : G.Connected) :
    ∃ r : ℝ, IsGreatest {s | W.charpoly.IsRoot s} r ∧ (∀ s, A.charpoly.IsRoot s → s ≤ r) ∧
      (A.charpoly.IsRoot r ↔
        ∃ side : V → Bool, ∀ ⦃i j⦄, G.Adj i j → σ s(i, j) = (side i ^^ side j)) := by
  classical
  obtain ⟨r, v, pos, eig⟩ := has_perron h conn
  have non : v ≠ 0 := fun eq => by
    obtain ⟨i⟩ := conn.nonempty; have := pos i; rw [eq] at this; exact lt_irrefl _ this
  have root := (eigen_root W r).mpr ⟨v, non, eig⟩
  have plain : Represents G (fun _ => false) W W := ⟨h.symmetric, h.positive, h.off, fun _ _ => rfl⟩
  refine ⟨r, ⟨root, fun s hs => (max_test plain conn pos eig hs).1⟩,
    fun s hs => (max_test h conn pos eig hs).1, ?_⟩
  exact ⟨fun hr => (max_test h conn pos eig hr).2 rfl, fun ok => ((acharya h).1.mpr ok).symm ▸ root⟩

/-- **Switching sides recovered from reference walks.** Fix a root and one walk from it
to each vertex. Label a vertex by the parity of negative edges along its chosen walk.
These finitely many edge-counts recover the switching signs whenever the signing is balanced.

Source: Hameed et al., [§2, Theorem 2.2, p. 4](https://arxiv.org/pdf/2005.06202v2#page=4), recalling Harary's path criterion; the choices here may be arbitrary walks. -/
@[expose] public def referenceSide (σ : Sym2 V → Bool) {r : V} (paths : ∀ v, G.Walk r v) (v : V) :=
  decide (¬Even ((paths v).edges.countP σ))

omit [Fintype V] [DecidableEq V] in
private lemma induced_reference {r : V} (paths : ∀ v, G.Walk r v) (ok : ColorableSign G σ) :
    ∀ ⦃i j⦄, G.Adj i j → σ s(i, j) = (referenceSide σ paths i ^^ referenceSide σ paths j) := by
  obtain ⟨side, hs⟩ := ok
  have val (v) : referenceSide σ paths v = (side r ^^ side v) := by
    have e := Walk.even_countP_iff_of_forall_mem_darts σ (paths v) (side := side)
      (fun d _ => hs d.adj)
    simp only [referenceSide, e]; cases side r <;> cases side v <;> decide
  intro i j edge; rw [val, val, hs edge]; cases side r <;> cases side i <;> cases side j <;> rfl

/-- **Constructive switching or negative closed-walk certificate.** Choose a walk from a root
to every vertex. The reference sides disagree with the sign of edge $ij$ exactly when the walk
to $i$, across $ij$ and back from $j$ has negative sign. With strictly positive weight on every
host edge, the signed and unsigned spectra agree exactly when every edge passes this test.

Source: Hameed et al., [§2, Theorems 2.1–2.4, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=4), combining the cited Harary and Acharya balance criteria. -/
public theorem reference_certificate (h : Represents G σ W A) {r : V} (paths : ∀ v, G.Walk r v) :
    (A.charpoly = W.charpoly ↔
      ∀ ⦃i j⦄, G.Adj i j → σ s(i, j) = (referenceSide σ paths i ^^ referenceSide σ paths j)) ∧
    ∀ (i j : V) (edge : G.Adj i j), σ s(i, j) ≠
      (referenceSide σ paths i ^^ referenceSide σ paths j) ↔
      ¬Even (((paths i).append (.cons edge (paths j).reverse)).edges.countP σ) := by
  refine ⟨⟨fun eq => induced_reference paths ((acharya h).1.mp eq),
    fun good => (acharya h).1.mpr ⟨_, good⟩⟩, ?_⟩
  intro i j edge
  simp only [referenceSide, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse,
    List.countP_append, List.countP_cons, List.countP_reverse]
  cases sg : σ s(i, j) <;> by_cases p : Even ((paths i).edges.countP σ) <;>
    by_cases q : Even ((paths j).edges.countP σ) <;>
    simp [p, q, Nat.even_add, Nat.even_add_one]

/-- **One lazy return moment detects balance.** Assume strictly positive weight on every host
edge and choose any $N$ at least the number of vertices. The trace of $(I+W)^N$ dominates
that of $(I+A)^N$, with equality exactly for a balanced signing. Without the identity shift,
a single power can miss negative closed walks of the opposite parity.

Source: Acharya’s positive-weight criterion as restated in Hameed et al.,
[Theorem 2.4, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5). Estrada and Benzi,
[§II, (1)–(4), p. 042802-2](https://strathprints.strath.ac.uk/68212/1/Estrada_Benzi_PRE_2014_a_walk_based_measure_of_balance_in_signed_networks_detecting_a_lack_of_balance.pdf#page=2),
compare positive and negative closed walks on unit-weight signed networks, weighting lengths by
inverse factorials. The finite test here uses the binomial coefficients of a single shifted
power, not the matrix exponential. -/
public theorem lazy_moment (h : Represents G σ W A) (N : ℕ) (enough : Fintype.card V ≤ N) :
    ((A + 1) ^ N).trace ≤ ((W + 1) ^ N).trace ∧
    (((A + 1) ^ N).trace = ((W + 1) ^ N).trace ↔ A.charpoly = W.charpoly) := by
  classical
  have expand (B : Matrix V V ℝ) : ((B + 1) ^ N).trace =
      ∑ k ∈ range (N + 1), (N.choose k : ℝ) * (B ^ k).trace := by
    rw [Commute.add_pow (Commute.one_right B), Matrix.trace_sum]
    apply sum_congr rfl; intro k _; simp only [one_pow, mul_one]
    rw [show (↑(N.choose k) : Matrix V V ℝ) = (N.choose k) • 1 by simp,
      Matrix.mul_smul, mul_one, trace_smul, nsmul_eq_mul]
  let gap (k : ℕ) := (N.choose k : ℝ) * ((W ^ k).trace - (A ^ k).trace)
  have total : ((W + 1) ^ N).trace - ((A + 1) ^ N).trace = ∑ k ∈ range (N + 1), gap k := by
    rw [expand, expand, ← sum_sub_distrib]; exact sum_congr rfl (fun k _ => (mul_sub ..).symm)
  have nn (k) : 0 ≤ gap k := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (trace_moment h k).1)
  have le := sum_nonneg (s := range (N + 1)) (fun k _ => nn k)
  refine ⟨by linarith, ⟨?_, ?_⟩⟩
  · intro eq; apply (acharya h).2.mpr; intro k hk
    have zero : (∑ k ∈ range (N + 1), gap k) = 0 := by linarith
    have val := (sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp zero k (mem_range.mpr (by omega))
    have pos : 0 < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (hk.trans enough)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp val).resolve_left pos.ne')).symm
  · intro eq; rw [expand, expand]; simp only [trace_from_charpoly eq]

omit [Fintype V] [DecidableEq V] in
private lemma negated (h : Represents G σ W A) : Represents G (fun e => !(σ e)) W (-A) := by
  refine ⟨h.symmetric, h.positive, h.off, fun i j => ?_⟩
  rw [Matrix.neg_apply, h.signed]; cases σ s(i, j) <;> simp
private lemma neg_root (B : Matrix V V ℝ) (r : ℝ) :
    (-B).charpoly.IsRoot r ↔ B.charpoly.IsRoot (-r) := by
  rw [eigen_root, eigen_root]; apply exists_congr; intro x; apply and_congr_right; intro _
  rw [neg_mulVec, neg_smul]; exact neg_eq_iff_eq_neg

/-- **The two peripheral eigenvalues distinguish balance from antibalance.** On a connected graph
with strictly positive weight on every host edge, let $r$ be the largest unsigned eigenvalue.
Every signed eigenvalue lies in $[-r,r]$. The upper endpoint occurs exactly for balance, the
lower exactly for balance after negating every edge sign. Equality of spectral radii alone is
not a test for balance. The endpoints coincide for the singleton graph.

Source: Stanić,
[§2, (2.1) and Lemma 2.1, p. 105](https://amc-journal.eu/index.php/amc/article/download/1740/1371#page=3),
gives the Rayleigh bound and its equality case for the algebraically largest eigenvalue of a
connected unweighted signed graph. Hameed, Shijin, Soorya, Germina and Zaslavsky,
[Theorem 2.6 and Corollary 2.7, p. 6](https://arxiv.org/pdf/2005.06202v2#page=6), restate the
criterion and extend it to positive edge weights. The lower endpoint follows here by applying
the upper-endpoint criterion to the negated signing. -/
public theorem peripheral (h : Represents G σ W A) (conn : G.Connected) :
    ∃ r : ℝ, IsGreatest {s | W.charpoly.IsRoot s} r ∧ (∀ s, A.charpoly.IsRoot s → |s| ≤ r) ∧
      (A.charpoly.IsRoot r ↔
        ∃ side : V → Bool, ∀ ⦃i j⦄, G.Adj i j → σ s(i, j) = (side i ^^ side j)) ∧
      (A.charpoly.IsRoot (-r) ↔
        ∃ side : V → Bool, ∀ ⦃i j⦄, G.Adj i j → (!(σ s(i, j))) = (side i ^^ side j)) := by
  obtain ⟨r, top, ub, eq⟩ := perron_criterion h conn
  obtain ⟨r', top', ub', eq'⟩ := perron_criterion (negated h) conn
  have val := top'.unique top; subst r'
  refine ⟨r, top, fun s hs => abs_le.mpr ⟨?_, ub s hs⟩, eq, (neg_root A r).symm.trans eq'⟩
  have root : (-A).charpoly.IsRoot (-s) := (neg_root A (-s)).mpr (by simpa using hs)
  linarith [ub' (-s) root]

/-- **Integer return-moment comparison.** Given two integer matrices, compare their
identity-shifted trace moments at order $|V|$. This finite test uses only integer
arithmetic. Its inputs are matrices, so the caller can use any edge-indexing convention.

Source: The finite integer test here specializes the shifted-moment consequence of Acharya’s
positive-weight criterion in Hameed et al.,
[Theorem 2.4, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5). -/
@[expose] public def check (B S : Matrix V V ℤ) : Bool :=
  decide (((S + 1) ^ Fintype.card V).trace = ((B + 1) ^ Fintype.card V).trace)

/-- **Certified integer-matrix balance decision.** If the real casts of the two integer
matrices represent the unsigned and signed versions with strictly positive edge weights,
the integer comparison accepts precisely the labelings induced by vertex signs. No
factorization of a characteristic polynomial or numerical spectral tolerance is used.

Source: Hameed et al., [Theorem 2.4, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5), for the weighted equivalence used in this finite exact specialization. -/
public theorem check_iff (B S : Matrix V V ℤ)
    (h : Represents G σ ((Int.castRingHom ℝ).mapMatrix B) ((Int.castRingHom ℝ).mapMatrix S)) :
    check B S = true ↔ ∃ side : V → Bool, ∀ ⦃i j⦄, G.Adj i j → σ s(i, j) = (side i ^^ side j) := by
  let f := Int.castRingHom ℝ; let n := Fintype.card V
  have cast (M : Matrix V V ℤ) : f (((M + 1) ^ n).trace) = ((f.mapMatrix M + 1) ^ n).trace := by
    rw [AddMonoidHom.map_trace]; change (f.mapMatrix ((M + 1) ^ n)).trace = _
    rw [map_pow, map_add, map_one]
  rw [← (acharya h).1, ← (lazy_moment h n le_rfl).2]; unfold check; rw [decide_eq_true_eq]
  exact ⟨fun eq => (cast S).symm.trans ((congrArg f eq).trans (cast B)), fun eq => by
    have he : ((((S + 1) ^ n).trace : ℤ) : ℝ) = (((B + 1) ^ n).trace : ℤ) :=
      (cast S).trans (eq.trans (cast B).symm)
    exact_mod_cast he⟩

/-- **Spectral balance with an edge-indexed signing.** For an actual Mathlib edge labeling
(`true` means negative), the positive-weight signed spectrum agrees with the unsigned
one exactly when the existing Harary predicate `IsInducedBy` holds for some assignment.
The values of the extension off the edge set play no role. This interface defines no
new signed adjacency matrix or lift.

Source: Hameed et al., [Theorems 2.1 and 2.4, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=5), for Acharya's spectral criterion in Harary's bipartition form. -/
public theorem edgeLabeling_iff (sign : EdgeLabeling G Bool) (h : Represents G σ W A)
    (agrees : ∀ ⦃i j⦄ (e : G.Adj i j), σ s(i, j) = sign.get i j e) :
    A.charpoly = W.charpoly ↔ ∃ side : V → Bool, sign.IsInducedBy side := by
  rw [(acharya h).1]; apply exists_congr; intro side; constructor
  · exact fun hs _ _ e => (agrees e).symm.trans (hs e)
  · exact fun hs _ _ e => (agrees e).trans (hs e)

/-- **Exact negative-walk count for unit edge weights.** Half the difference of the
unsigned and signed walk entries is the number of negative walks of exactly $k$ steps
between the specified vertices, including repeated vertices and edges. The right side
uses Mathlib's finite walk enumeration.

Source: Zaslavsky, *Matrices in the Theory of Signed Simple Graphs*,
[§II.B, Theorem II.1, p. 7](https://arxiv.org/pdf/1303.3083#page=7): with unit weights a signed
matrix entry of a power counts positive walks minus negative walks. The unsigned entry counts
both kinds, so half the difference counts the negative walks. -/
public theorem unit_walk_count [DecidableRel G.Adj] (h : Represents G σ (G.adjMatrix ℝ) A)
    (k : ℕ) (i j : V) :
    ((G.adjMatrix ℝ) ^ k) i j - (A ^ k) i j =
    2 * ((G.finsetWalkLength k i j).filter (fun p => ¬Even (p.edges.countP σ))).card := by
  classical
  have one {u v} (p : G.Walk u v) : walkMass (G.adjMatrix ℝ) p = 1 := by
    induction p with
    | nil => rfl
    | cons edge _ ih => simp [walkMass, adjMatrix_apply, edge, ih]
  rw [walk_deficit h]; congr 1
  let T := (G.finsetWalkLength k i j).filter (fun p => ¬Even (p.edges.countP σ))
  have e : {p : Paths G k i j // ¬Even (p.val.edges.countP σ)} ≃ ↥T := {
    toFun p := ⟨p.val.val, mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr p.val.prop, p.prop⟩⟩
    invFun p := ⟨⟨p.val, mem_finsetWalkLength_iff.mp (mem_filter.mp p.prop).1⟩,
      (mem_filter.mp p.prop).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  simp_rw [one]
  have term (p : Paths G k i j) :
      (if Even (p.val.edges.countP σ) then (0 : ℝ) else 1) =
      if ¬Even (p.val.edges.countP σ) then 1 else 0 := by
    split_ifs <;> simp_all
  simp_rw [term]; rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_coe]

end SimpleGraph.SpectralBalance
