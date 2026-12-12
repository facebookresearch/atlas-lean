/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
# Adjacency polynomials counting nonbacktracking vertex walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1)–(2), p. 123. Vadhan asks for closed-walk lower bounds using the regular tree
and a spectral moment bound. The exact nonbacktracking endpoint recurrence here counts a different
class of walks; it is not the Ihara criterion or the asymptotic bound.
-/

public section

namespace MathlibExt.Combinatorics.ReducedWalk

open Finset Matrix Polynomial

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Nonbacktracking vertex-sequence test.** On a loopless undirected simple graph with
decidable vertex equality and adjacency, a word of $n$ arrivals starts at $u$ and must end at
$v$. Consecutive vertices must be adjacent. The next vertex may not equal the preceding vertex
when one is supplied; initially use `none`. Vertices may repeat after three or more steps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, counts ordinary returns; this finite word test isolates walks
without immediate reversals. -/
@[expose] def accepts (v : V) : (n : ℕ) → Option V → V → (Fin n → V) → Bool
  | 0, _, u, _ => decide (u = v)
  | n + 1, p, u, w => decide (G.Adj u (w 0) ∧ p ≠ some (w 0)) &&
      accepts v n (some u) (w 0) (fun i ↦ w i.succ)

/-- **Intrinsic criterion on all the vertices of a nonempty walk.** On any undirected simple
graph with decidable vertex equality and adjacency, a word $s_0,\ldots,s_{n+1}$ passes the
endpoint test precisely when it ends at $v$, consecutive vertices are adjacent, and each
$s_i$ differs from $s_{i+2}$. There is no distinctness condition at longer distances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, considers ordinary walks. The two-step distinctness criterion here
verifies which of those vertex words we retain. -/
theorem word_iff (v : V) (n : ℕ) (s : Fin (n + 2) → V) :
    accepts G v (n + 1) none (s 0) (fun i ↦ s i.succ) = true ↔
      s (Fin.last (n + 1)) = v ∧ (∀ i : Fin (n + 1), G.Adj (s i.castSucc) (s i.succ)) ∧
        ∀ i : Fin n, s i.castSucc.castSucc ≠ s i.succ.succ := by
  induction n with
  | zero => simp [accepts, Fin.forall_fin_one, and_comm]
  | succ n ih =>
    let t (i : Fin (n + 2)) := s i.succ
    have first : accepts G v (n + 2) none (s 0) (fun i ↦ s i.succ) = true ↔
        G.Adj (s 0) (t 0) ∧ s 0 ≠ t 1 ∧ accepts G v (n + 1) none (t 0) (fun i ↦ t i.succ) := by
      simp [accepts, t, and_assoc]; tauto
    rw [first, ih t]; dsimp only [t]
    rw [Fin.forall_fin_succ (P := fun i : Fin (n + 2) ↦ G.Adj (s i.castSucc) (s i.succ)),
      Fin.forall_fin_succ (P := fun i : Fin (n + 1) ↦ s i.castSucc.castSucc ≠ s i.succ.succ)]
    simp only [Fin.castSucc_succ, Fin.castSucc_zero, ← Fin.succ_last]; tauto

variable [Fintype V] (R : Type*) [CommRing R]

/-- **Endpoint count matrix.** For a finite simple graph with decidable equality and
adjacency, the $(u,v)$ entry counts exactly the length-$n$ vertex words from $u$ to $v$ that
never immediately reverse. The natural count is cast into any commutative ring $R$ for matrix
subtraction; use $R=ℤ$ for exact integer counts. The empty word contributes when $u=v$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1)–(2), p. 123, compares counts of ordinary closed walks to spectral data. This
endpoint matrix instead counts reduced walks. -/
@[expose] def count (n : ℕ) : Matrix V V R := fun u v ↦
  ((univ.filter fun w : Fin n → V ↦ accepts G v n none u w).card : R)

private abbrev restricted (n : ℕ) (p : Option V) (u v : V) : R :=
  ∑ w : Fin n → V, if accepts G v n p u w then 1 else 0

private lemma free (n : ℕ) (u v : V) : count G R n u v = restricted G R n none u v := by
  simp [count, restricted, sum_boole]

private lemma start (v u : V) (p : Option V) :
    restricted G R 0 p u v = if u = v then 1 else 0 := by simp [restricted, accepts]

private lemma step (n : ℕ) (u v : V) (p : Option V) : restricted G R (n + 1) p u v =
    ∑ j ∈ G.neighborFinset u, if p = some j then 0 else restricted G R n (some u) j v := by
  unfold restricted
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ V)).sum_comp, Fintype.sum_prod_type,
    G.neighborFinset_eq_filter, sum_filter]
  apply sum_congr rfl; intro j _
  change (∑ w : Fin n → V, if accepts G v (n + 1) p u (Fin.cons j w) then (1 : R) else 0) = _
  by_cases h : G.Adj u j <;> by_cases e : p = some j <;> simp [accepts, h, e]

private lemma free_succ (n : ℕ) (u v : V) :
    count G R (n + 1) u v = ∑ j ∈ G.neighborFinset u, restricted G R n (some u) j v := by
  rw [free, step]; simp

-- Prepending an adjacent vertex removes precisely the continuations starting back toward it.
private lemma ban {u j : V} (e : G.Adj u j) (v : V) (n : ℕ) :
    restricted G R (n + 1) (some j) u v =
      count G R (n + 1) u v - restricted G R n (some u) j v := by
  rw [step, free_succ, ← add_sum_erase _ _ ((G.mem_neighborFinset u j).mpr e)]
  rw [← add_sum_erase _ _ ((G.mem_neighborFinset u j).mpr e)]
  simp only [Option.some.injEq, ite_true, zero_add, add_sub_cancel_left]
  apply sum_congr rfl; intro i hi; rw [ite_eq_right (Ne.symm (ne_of_mem_erase hi))]

/-- **Initial terms and the exceptional two-step correction.** For a finite undirected simple
graph with decidable equality and adjacency and commutative coefficient ring $R$, let $A$ be
the unnormalized adjacency matrix. Then $N_0=I$, $N_1=A$, and $N_2=A^2-Δ$ where $Δ$ is the
diagonal of vertex degrees. Thus on a $D$-regular graph the correction is $DI$, not $(D-1)I$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, concerns ordinary returns. The distinction at the first possible
reversal is computed here. -/
theorem initial : count G R 0 = 1 ∧ count G R 1 = G.adjMatrix R ∧
    count G R 2 = G.adjMatrix R ^ 2 - diagonal (fun u ↦ (G.degree u : R)) := by
  have h0 : count G R 0 = 1 := by ext u v; rw [free, start, Matrix.one_apply]
  have h1 : count G R 1 = G.adjMatrix R := by
    ext u v; rw [free_succ]; simp only [start, sum_ite_eq', G.mem_neighborFinset, G.adjMatrix_apply]
  refine ⟨h0, h1, ?_⟩; ext u v; rw [show 2 = 1 + 1 from rfl, free_succ]
  have eq j (hj : j ∈ G.neighborFinset u) := ban G R ((G.mem_neighborFinset u j).mp hj).symm v 0
  rw [sum_congr rfl eq, sum_sub_distrib, h1, Matrix.sub_apply, sq, G.adjMatrix_mul_apply]
  simp only [start]
  by_cases h : u = v
  · subst v; simp
  · simp [h]

/-- **Endpoint recurrence, before assuming regularity.** For every finite simple undirected
graph with decidable equality and adjacency, over any commutative ring, for $r\ge1$ the
entry of $N_{r+2}$ is the corresponding entry of $A N_{r+1}$ minus $(\deg(u)-1)N_r(u,v)$.
A residual nonempty walk already uses one first neighbor of $u$, so exactly that neighbor
cannot be chosen for the discarded reversal. No graph connectivity is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1)–(2), p. 123, asks about ordinary returns; this split of forbidden
continuations is a separate finite count. -/
theorem endpoint (n : ℕ) (u v : V) : count G R (n + 3) u v =
    (G.adjMatrix R * count G R (n + 2)) u v - ((G.degree u : R) - 1) * count G R (n + 1) u v := by
  rw [free_succ, G.adjMatrix_mul_apply]
  have bad j (hj : j ∈ G.neighborFinset u) :=
    ban G R ((G.mem_neighborFinset u j).mp hj).symm v (n + 1)
  rw [sum_congr rfl bad, sum_sub_distrib]
  have tail j (hj : j ∈ G.neighborFinset u) := ban G R ((G.mem_neighborFinset u j).mp hj) v n
  rw [sum_congr rfl tail, sum_sub_distrib, ← free_succ, sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul]; ring

/-- **Regular nonbacktracking matrix recurrence.** For a finite simple undirected $D$-regular
graph with decidable equality and adjacency, the unnormalized endpoint matrices over any
commutative ring satisfy $N_2=A^2-DI$ and $N_{r+2}=A N_{r+1}-(D-1)N_r$ for every $r\ge1$.
Degree zero and degree one are permitted; subtraction by one takes place in the ring.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1)–(2), p. 123, is about ordinary returns. These unnormalized matrix equalities
are derived here and do not assert an Ihara formula. -/
theorem regular {d : ℕ} (hd : G.IsRegularOfDegree d) :
    count G R 2 = G.adjMatrix R ^ 2 - (d : R) • (1 : Matrix V V R) ∧ ∀ n,
    count G R (n + 3) = G.adjMatrix R * count G R (n + 2) - ((d : R) - 1) • count G R (n + 1) := by
  constructor
  · rw [(initial G R).2.2]; congr 1; ext i j; by_cases h : i = j <;>
      simp [h, hd j]
  · intro n; ext u v
    simpa only [hd u, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using endpoint G R n u v

/-- **Nonbacktracking adjacency polynomials.** Given a natural degree $D$ and a commutative
ring $R$, the polynomials are $1,X,X^2-D$, then $p_{r+2}=Xp_{r+1}-(D-1)p_r$ for $r≥1$.
No field, division, positive degree or graph is needed to define them.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(2), p. 123, suggests a trace argument for ordinary adjacency powers. The
polynomial for reduced walks is derived here. -/
@[expose] noncomputable def poly (d : ℕ) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 - C (d : R)
  | n + 3 => X * poly d (n + 2) - C ((d : R) - 1) * poly d (n + 1)

/-- **Reduced-walk counts are polynomial evaluations.** In every finite loopless undirected
$D$-regular simple graph with decidable vertex equality and adjacency, and every commutative
ring $R$, the integer endpoint counts cast to $R$ agree at each length $n$ with $p_n(A)$.
This is an identity of matrices, not merely a statement about eigenvalues.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(2), p. 123, handles ordinary even returns. This polynomial identity follows
from the reduced-walk recurrence here. -/
theorem polynomial_matrix {d : ℕ} (hd : G.IsRegularOfDegree d) (n : ℕ) :
    count G R n = aeval (G.adjMatrix R) (poly R d n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simpa [poly] using (initial G R).1
    · simpa [poly] using (initial G R).2.1
    · rw [poly, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      exact (regular G R hd).1
    · rw [(regular G R hd).2, ih (n + 2) (by omega), ih (n + 1) (by omega)]
      simp [poly, Algebra.smul_def]

/-- **Eigenmode transfer.** For any finite undirected $D$-regular simple graph with decidable
equality and adjacency, any commutative coefficient ring $R$, and any vector $x$ satisfying
$Ax=λx$, the length-$n$ count matrix sends $x$ to $p_n(λ)x$. Taking the eigenvector nonzero
gives the usual eigenmode interpretation over the reals; no division by its norm is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(2), p. 123, uses the spectrum of ordinary powers; the mode transfer for reduced
walks is proved here. -/
theorem eigenmode {d : ℕ} (hd : G.IsRegularOfDegree d) (x : V → R) (l : R)
    (he : G.adjMatrix R *ᵥ x = l • x) (n : ℕ) :
    count G R n *ᵥ x = (poly R d n).eval l • x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp [poly, (initial G R).1]
    · simpa [poly, (initial G R).2.1] using he
    · rw [(regular G R hd).1, sub_mulVec, smul_mulVec, one_mulVec, sq,
        ← mulVec_mulVec, he, mulVec_smul, he]
      simp [poly, sub_smul, smul_smul, sq]
    · rw [(regular G R hd).2, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ih (n + 2) (by omega),
        ih (n + 1) (by omega), mulVec_smul, he]
      simp only [poly, eval_sub, eval_mul, eval_X, eval_C, sub_smul, smul_smul]; rw [mul_comm l]

private lemma value_degree (d : ℕ) (n : ℕ) :
    (poly R d (n + 1)).eval (d : R) = (d : R) * ((d : R) - 1) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [poly]
    · simp [poly]; ring
    · simp only [poly, eval_sub, eval_mul, eval_X, eval_C, ih (n + 1) (by omega), ih n (by omega)]
      rw [pow_succ, pow_succ]; ring

/-- **Row sum of all reduced walks of positive length.** From each start vertex in a finite
undirected $D$-regular simple graph with decidable equality and adjacency there are
$D(D-1)^n$ reduced walks of length $n+1$, counted in any commutative ring $R$. The first
step has $D$ choices, every subsequent step excludes the unique edge just traversed. For
$D=1$ the length-two count vanishes; for $D=0$ every positive length has zero count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, concerns ordinary tree returns. This exact total for reduced walks
is obtained by evaluation at the constant mode. -/
theorem row_sum {d : ℕ} (hd : G.IsRegularOfDegree d) (n : ℕ) (u : V) :
    ∑ v, count G R (n + 1) u v = (d : R) * ((d : R) - 1) ^ n := by
  have e : G.adjMatrix R *ᵥ (1 : V → R) = (d : R) • (1 : V → R) := by
    funext j; exact G.adjMatrix_mulVec_const_apply_of_regular (v := j) (a := (1 : R)) hd
  have h := congrFun (eigenmode G R hd 1 d e (n + 1)) u
  simpa [mulVec, dotProduct, value_degree] using h

/-- **Natural-number total of accepted endpoint words.** In a finite undirected simple
$D$-regular graph with decidable equality and adjacency, the cardinalities of the disjoint
endpoint classes for words of length $n+1$ from $u$ sum to $D(D-1)^n$ in the naturals,
also when $D=0$. Connectivity and large girth are not assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, counts ordinary returns. This natural-number count concerns reduced
words to all endpoints instead. -/
theorem card_words {d : ℕ} (hd : G.IsRegularOfDegree d) (n : ℕ) (u : V) :
    ∑ v, (univ.filter fun w : Fin (n + 1) → V ↦ accepts G v (n + 1) none u w).card =
      d * (d - 1) ^ n := by
  have h := row_sum G ℤ hd n u
  unfold count at h
  cases d with
  | zero => rw [zero_mul]; simp only [Nat.cast_zero, zero_mul] at h; exact_mod_cast h
  | succ d =>
    rw [Nat.add_sub_cancel]; simp only [Nat.cast_succ, add_sub_cancel_right] at h
    exact_mod_cast h

/-- **Trace counts closed reduced walks via the real adjacency spectrum.** For a finite
undirected simple $D$-regular graph with decidable adjacency and vertex equality, sum the
actual reduced length-$n$ counts from each start back to itself. This equals the sum of
$p_n(λ)$ over the real adjacency eigenvalues with multiplicities. The Hermitian witness is
for the unnormalized symmetric adjacency matrix. Reduction is along the linear word: the
closing step is not additionally tested against the first step at the seam.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(2), p. 123, suggests tracing ordinary powers for ordinary returns. Here the
trace uses the nonbacktracking count polynomial. -/
theorem closed_trace {d : ℕ} (hd : G.IsRegularOfDegree d) (n : ℕ)
    (hA : (G.adjMatrix ℝ).IsHermitian := by
      ext i j; simpa only [conjTranspose_apply, star_trivial] using G.isSymm_adjMatrix.apply i j) :
    (∑ u, count G ℝ n u u) = ∑ i, (poly ℝ d n).eval (hA.eigenvalues i) := by
  let U := hA.eigenvectorUnitary; let N := count G ℝ n
  let e i := (poly ℝ d n).eval (hA.eigenvalues i)
  have eq : N * (U : Matrix V V ℝ) = U * diagonal e := by
    ext i j; rw [mul_diagonal]; change (N *ᵥ (hA.eigenvectorBasis j).ofLp) i = _
    rw [eigenmode G ℝ hd _ _ (hA.mulVec_eigenvectorBasis j)]
    simp [U, e, mul_comm]
  change N.trace = _
  calc N.trace = (N * U * star (U : Matrix V V ℝ)).trace := by simp [mul_assoc]
       _ = (diagonal e).trace := by rw [eq, trace_mul_cycle]; simp
       _ = _ := trace_diagonal _

end MathlibExt.Combinatorics.ReducedWalk
