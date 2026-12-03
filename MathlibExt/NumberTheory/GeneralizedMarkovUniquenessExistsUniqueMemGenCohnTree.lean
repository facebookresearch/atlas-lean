/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import MathlibExt.NumberTheory.GeneralizedMarkovCharacteristic
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessVieta
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Adjugate
import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroupTrace
import Mathlib.Tactic.FinCases
import MathlibExt.NumberTheory.GeneralizedMarkovEquation
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vertices of generalized Markov and Cohn trees

Generalized Cohn triples and trees, built on the generalized Cohn matrices of
`MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul`. Both children of any
$k$-generalized Cohn triple are $k$-generalized Cohn triples for $k \in \mathbb{N}$.
A $k$-generalized Cohn triple with associated entries $(a,b,c)$ and $a < b$, $c < b$ lies at a
unique pair of tree parameter and path in the generalized Cohn trees. For each natural $k$
and integer $\ell$, the middle matrix uniquely determines the path in $\mathrm{WGCT}(k,\ell)$,
and hence also in its left subtree $\mathrm{GCT}(k,\ell)$. The middle matrix index lies strictly
between the endpoint indices; the two branches stay on opposite sides of it.
In the classical case
$k=0$, every Markov triple $(a,b,c)$ with $a \le b$ and $c \le b$ lifts to a Cohn triple by taking
left and right steps from a Cohn triple over $(1,1,1)$, and both steps act by Vieta jumping on the
$(1,2)$-entries of any classical Cohn triple. For any natural number $k$, the $k$-generalized
Cohn triples associated with $(1,1,1)$ are precisely the displayed root triples parametrized
by $\ell \in \mathbb{Z}$.

For every natural number $k$, each vertex of the $k$-generalized Markov tree is a
$k$-generalized Markov triple, and every such triple $(a,b,c)$ with $a < b$ and $c < b$ occurs
at exactly one path. The ordering of the endpoints identifies the last move, and a Vieta jump
at the middle entry recovers the preceding vertex.

For every natural number $k$, the two first moves of the wide tree lead to the same triple.
Thus every wide vertex is a $k$-generalized Markov triple, and each such triple $(a,b,c)$ with
$a < b$ and $c < b$ occurs on exactly one path in each first branch.

For every natural number $k$, the affine image of the $k$-generalized Markov tree
consists of induced positive solutions of the second equation. Every induced solution
$(a,b,c)$ with $a < b$ and $c < b$ occurs along a unique path.

For classical Markov triples with a common maximum $m \ge 5$, a common signed characteristic
residue $0 < x < m$ determines the other entries up to order. Reversing the endpoints absorbs
the sign; in the left Cohn subtree the resulting residue is the middle matrix's upper-left entry.

## References

* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, pp. 1–27, Proposition 1.11 (p. 5;
  congruence on p. 6) for the statement. The Cohn-matrix proof follows Section 4.1,
  Lemma 4.5 (pp. 20–21) and the final step of the proof of Theorem 1.5 (p. 22), specialized
  to $k=0$. See also Theorems 1.9 and 3.5,
  Proposition 2.1 and Corollary 2.2 (p. 7), Proposition 2.4 (p. 8), Corollary 2.8 (p. 9),
  Propositions 3.4 (p. 10) and 3.17 (p. 16), Theorem 3.13 (pp. 15–16),
  Definition 3.14 (p. 15), Corollary 3.16 (p. 16), and Sections 2 and 3.1
  (numerical descent and lifting). https://math.colgate.edu/~integers/aa91/aa91.pdf#page=7
* Martin Aigner, *Markov's Theorem and 100 Years of the Uniqueness Conjecture:
  A Mathematical Journey from Irrational Numbers to Perfect Matchings*, Springer, Cham, 2013,
  Theorems 4.7 and 4.8, as cited by Gyoda and Maruyama for Theorem 1.9 and the $k=0$ case of
  Proposition 3.4, respectively, and Proposition 3.15, cited for characteristic-number uniqueness.
  https://doi.org/10.1007/978-3-319-00888-2
* The proof of Proposition 3.4 reuses `cohn_wide_root`, `IsGenCohnTriple.step` and the entrywise
  identification `cohn_root` from this module.
* Yasuaki Gyoda and Kodai Matsushita, *Generalization of Markov Diophantine Equation via
  Generalized Cluster Algebra*, Electronic Journal of Combinatorics 30 (4) (2023), #P4.10,
  pp. 1–20, Theorem 1 (p. 2), as cited by Gyoda and Maruyama for the numerical tree.
  https://www.combinatorics.org/ojs/index.php/eljc/article/view/v30i4p10/pdf
* The numerical tree proof reuses `markov_child`, `markov_jump`, `markov_descent_lt` and
  `markov_equal_endpoints` in this module and uses the descent and last-step analysis of
  `cohn_exists` and `cohn_tree_injective` for numerical rather than matrix vertices.
* The second tree uses `genMarkovTree_isGenMarkovTriple_and_once` from this module and
  `genMarkov_iff_genSecondMarkov` from `MathlibExt.NumberTheory.GeneralizedMarkovEquation`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The matrix $S$ of the generalized Cohn triple relation.** For a natural number $k$, $S$
is the $2 \times 2$ integer matrix

$$S = \begin{pmatrix} k & 0 \\ 3k^2 + 3k & k \end{pmatrix}.$$

It is the matrix in the relation $Q = PR - S$ that defines $k$-generalized Cohn triples.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Definition 3.2. -/
public def genCohnS (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(k : ℤ), 0; 3 * (k : ℤ) ^ 2 + 3 * k, k]

/-- **Entries of the Cohn correction matrix.** For every natural number $k$, $S$ has both
diagonal entries $k$, lower-left entry $3k^2+3k$, and upper-right entry zero. -/
public theorem genCohnS_apply (k : ℕ) (i j : Fin 2) :
    genCohnS k i j =
      if i = j then (k : ℤ) else if i = 0 then 0 else 3 * (k : ℤ) ^ 2 + 3 * k := by
  fin_cases i <;> fin_cases j <;> simp [genCohnS]

/-- **Generalized Cohn triple.** Let $k$ be a natural number and let $S$ be the integer matrix
with rows $(k, 0)$ and $(3k^2 + 3k, k)$. A triple $(P, Q, R)$ of integer $2 \times 2$ matrices is
a $k$-generalized Cohn triple associated with natural numbers $(a, b, c)$ when $P$, $Q$ and $R$
are $k$-generalized Cohn matrices, $Q = PR - S$, the $(1, 2)$-entries of $P$, $Q$ and $R$ are
$a$, $b$ and $c$ respectively, and $(a, b, c)$ is a $k$-generalized Markov triple.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Definition 3.2. -/
public def IsGenCohnTriple (k : ℕ) (P Q R : Matrix (Fin 2) (Fin 2) ℤ) (a b c : ℕ) : Prop :=
  IsGenCohnMatrix k P ∧ IsGenCohnMatrix k Q ∧ IsGenCohnMatrix k R ∧ Q = P * R - genCohnS k ∧
    P 0 1 = a ∧ Q 0 1 = b ∧ R 0 1 = c ∧ IsGenMarkovTriple k a b c

/-- **The matrix $P_{1;\ell}$.** For a natural number $k$ and an integer $\ell$, $P_{1;\ell}$ is
the integer $2 \times 2$ matrix with first row $(\ell, 1)$ and second row
$(-\ell^2 + 2k\ell + 3\ell - 1, -\ell + 2k + 3)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.1. -/
public def genCohnP1 (k : ℕ) (ℓ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![ℓ, 1; -ℓ ^ 2 + 2 * k * ℓ + 3 * ℓ - 1, -ℓ + 2 * k + 3]

/-- **The matrix $Q_{1;\ell}$.** For a natural number $k$ and an integer $\ell$, $Q_{1;\ell}$ is
the $2 \times 2$ integer matrix

$$\begin{pmatrix} k + \ell + 1 & 1 \\ k^2 - \ell^2 + 3k + \ell + 1 & k - \ell + 2 \end{pmatrix}.$$

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.1. -/
public def genCohnQ1 (k : ℕ) (ℓ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![k + ℓ + 1, 1; (k : ℤ) ^ 2 - ℓ ^ 2 + 3 * k + ℓ + 1, k - ℓ + 2]

/-- **The matrix $R_{1;\ell}$.** For a natural number $k$ and an integer $\ell$, $R_{1;\ell}$ is
the $2 \times 2$ integer matrix

$$\begin{pmatrix} 2k + \ell + 2 & 1 \\ -\ell^2 - 2k\ell + 2k - \ell + 1 & -\ell + 1 \end{pmatrix}.$$

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.1. -/
public def genCohnR1 (k : ℕ) (ℓ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2 * k + ℓ + 2, 1; -ℓ ^ 2 - 2 * k * ℓ + 2 * k - ℓ + 1, -ℓ + 1]

/-- **One step of the wide generalized Cohn tree.** Fix a natural number $k$ and let $S$ be the
matrix of the $k$-generalized Cohn triple relation. On triples $(P, Q, R)$ of $2 \times 2$
integer matrices, the left step (encoded by the Boolean false) sends $(P, Q, R)$ to its left
child $(P, PQ - S, Q)$, and the right step (encoded by true) sends it to its right child
$(Q, QR - S, R)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.1. -/
public def genCohnStep (k : ℕ) : Bool →
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ →
      Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ
  | false, (P, Q, _) => (P, P * Q - genCohnS k, Q)
  | true, (_, Q, R) => (Q, Q * R - genCohnS k, R)

/-- **Left generalized Cohn step.** For any natural number $k$ and matrices $P,Q,R$, the left
child retains $P$ and $Q$ as its endpoints and has middle matrix $PQ-S$. -/
public theorem genCohnStep_false (k : ℕ) (P Q R : Matrix (Fin 2) (Fin 2) ℤ) :
    genCohnStep k false (P, Q, R) = (P, P * Q - genCohnS k, Q) := rfl

/-- **Right generalized Cohn step.** For any natural number $k$ and matrices $P,Q,R$, the right
child retains $Q$ and $R$ as its endpoints and has middle matrix $QR-S$. -/
public theorem genCohnStep_true (k : ℕ) (P Q R : Matrix (Fin 2) (Fin 2) ℤ) :
    genCohnStep k true (P, Q, R) = (Q, Q * R - genCohnS k, R) := rfl

/-- **Paths of generalized Cohn steps.** Fix a natural number $k$ and let $S$ be the integer
$2 \times 2$ matrix with rows $(k, 0)$ and $(3k^2 + 3k, k)$. For a triple $T$ of integer
$2 \times 2$ matrices and a path $w$, a finite sequence of left and right moves, this is the
triple obtained from $T$ by applying the moves of $w$ in order, where a left move sends
$(P, Q, R)$ to $(P, PQ - S, Q)$ and a right move sends $(P, Q, R)$ to $(Q, QR - S, R)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.10. -/
public def genCohnPath (k : ℕ)
    (T : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ)
    (w : List Bool) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  w.foldl (fun T d => genCohnStep k d T) T

/-- **The wide generalized Cohn tree.** Fix a natural number $k$ and an integer $\ell$, and let
$S = \begin{pmatrix} k & 0 \\ 3k^2 + 3k & k \end{pmatrix}$. The wide $k$-generalized Cohn tree
$\mathrm{WGCT}(k, \ell)$ is the binary tree of triples of $2 \times 2$ integer matrices whose
root is $(P_{1;\ell}, Q_{1;\ell}, R_{1;\ell})$, where

$$P_{1;\ell}=\begin{pmatrix}\ell & 1\\ -\ell^2+2k\ell+3\ell-1 & -\ell+2k+3\end{pmatrix},$$

$$Q_{1;\ell}=\begin{pmatrix}k+\ell+1 & 1\\ k^2-\ell^2+3k+\ell+1 & k-\ell+2\end{pmatrix},$$

$$R_{1;\ell}=\begin{pmatrix}2k+\ell+2 & 1\\ -\ell^2-2k\ell+2k-\ell+1 & -\ell+1\end{pmatrix},$$

and in which a vertex $(P, Q, R)$ has left child $(P, PQ - S, Q)$ and right child
$(Q, QR - S, R)$. For a path $w$, a finite sequence of left and right steps, the vertex of
$\mathrm{WGCT}(k, \ell)$ at $w$ is the triple reached from the root by taking the steps of $w$ in
order; the empty path gives the root.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.1. -/
public def wideGenCohnTree (k : ℕ) (ℓ : ℤ) (w : List Bool) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  genCohnPath k (genCohnP1 k ℓ, genCohnQ1 k ℓ, genCohnR1 k ℓ) w

/-- **Root of the wide generalized Cohn tree.** For any natural number $k$ and integer $\ell$,
the empty path in $\mathrm{WGCT}(k,\ell)$ gives $(P_{1;\ell},Q_{1;\ell},R_{1;\ell})$. -/
public theorem wideGenCohnTree_nil (k : ℕ) (ℓ : ℤ) :
    wideGenCohnTree k ℓ [] = (genCohnP1 k ℓ, genCohnQ1 k ℓ, genCohnR1 k ℓ) := rfl

/-- **Children in the wide generalized Cohn tree.** Let $k$ be a natural number, $\ell$ an
integer, and $S$ the integer matrix with rows $(k, 0)$ and $(3k^2 + 3k, k)$. For every path $w$
in the wide $k$-generalized Cohn tree $\mathrm{WGCT}(k, \ell)$, if $(P, Q, R)$ is the vertex at
$w$, then the vertex at $w$ followed by a left step is $(P, PQ - S, Q)$ and the vertex at $w$
followed by a right step is $(Q, QR - S, R)$; that is, each child is obtained from its parent by
one generalized Cohn step.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.1. -/
public theorem wideGenCohnTree_append_singleton (k : ℕ) (ℓ : ℤ) (w : List Bool) (d : Bool) :
    wideGenCohnTree k ℓ (w ++ [d]) = genCohnStep k d (wideGenCohnTree k ℓ w) := by
  simp [wideGenCohnTree, genCohnPath, List.foldl_append]

/-- **The $k$-generalized Cohn tree.** For $k \in \mathbb{N}$ and $\ell \in \mathbb{Z}$, the
$k$-generalized Cohn tree $\mathrm{GCT}(k, \ell)$ is the full subtree of the wide
$k$-generalized Cohn tree $\mathrm{WGCT}(k, \ell)$ rooted at the left child of its root. For a
finite sequence $w$ of left and right moves, this is the vertex of $\mathrm{GCT}(k, \ell)$
reached from its root along $w$, that is, the vertex of $\mathrm{WGCT}(k, \ell)$ reached from
the root of $\mathrm{WGCT}(k, \ell)$ by one left move followed by the moves of $w$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.1. -/
public def genCohnTree (k : ℕ) (ℓ : ℤ) (w : List Bool) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  wideGenCohnTree k ℓ (false :: w)

/- The narrow tree is the left subtree of the wide tree. -/
public theorem genCohnTree_eq_wideGenCohnTree (k : ℕ) (ℓ : ℤ) (w : List Bool) :
    genCohnTree k ℓ w = wideGenCohnTree k ℓ (false :: w) := rfl

/-- **Evaluate a path in the generalized Cohn tree.** For any natural $k$, integer $\ell$
and path $w$, iterate the steps of $w$ from the left child of the wide root. Its endpoints
are the displayed $P_{1;\ell}$ and $Q_{1;\ell}$, and its middle matrix is their product
minus $S$. -/
public theorem genCohnTree_foldl (k : ℕ) (ℓ : ℤ) (w : List Bool) :
    genCohnTree k ℓ w =
      let P : Matrix (Fin 2) (Fin 2) ℤ := !![ℓ, 1; -ℓ ^ 2 + 2 * k * ℓ + 3 * ℓ - 1,
        -ℓ + 2 * k + 3]
      let Q : Matrix (Fin 2) (Fin 2) ℤ := !![k + ℓ + 1, 1; (k : ℤ) ^ 2 - ℓ ^ 2 + 3 * k + ℓ + 1,
        k - ℓ + 2]
      w.foldl (fun T d => genCohnStep k d T) (P, P * Q - genCohnS k, Q) := by
  simp [genCohnTree, wideGenCohnTree, genCohnPath, genCohnStep_false, genCohnP1, genCohnQ1]

private theorem markov_rotate {k a b c : ℕ} (h : IsGenMarkovTriple k a b c) :
    IsGenMarkovTriple k b c a := by
  refine ⟨h.2.1, h.2.2.1, h.1, ?_⟩
  linear_combination h.2.2.2

private theorem markov_swap {k a b c : ℕ} (h : IsGenMarkovTriple k a b c) :
    IsGenMarkovTriple k c b a := by
  refine ⟨h.2.2.1, h.2.1, h.1, ?_⟩
  linear_combination h.2.2.2

private theorem markov_jump {k a b c : ℕ} (h : IsGenMarkovTriple k a b c) :
    let d := (a ^ 2 + k * a * c + c ^ 2) / b
    IsGenMarkovTriple k a d c ∧ d * b = a ^ 2 + k * a * c + c ^ 2 ∧
      d + b + k * (a + c) = (3 + 3 * k) * a * c := by
  intro d
  have hs : a ^ 2 + k * a * c + c ^ 2 + (b + k * (a + c)) * b =
      (3 + 3 * k) * a * c * b := by linear_combination h.2.2.2
  have hdvd : b ∣ a ^ 2 + k * a * c + c ^ 2 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left b (b + k * (a + c)))).mpr
    rw [hs]
    exact dvd_mul_left ..
  have hp : d * b = a ^ 2 + k * a * c + c ^ 2 := Nat.div_mul_cancel hdvd
  have hr : d + b + k * (a + c) = (3 + 3 * k) * a * c := by
    apply mul_right_cancel₀ h.2.1.ne'
    linear_combination hp + hs
  refine ⟨⟨h.1, ?_, h.2.2.1, ?_⟩, hp, hr⟩
  · apply Nat.pos_of_mul_pos_right (b := b)
    rw [hp]
    have ha := h.1
    positivity
  · linear_combination d * hr - hp

private theorem markov_child {k a b c : ℕ} (h : IsGenMarkovTriple k a b c)
    (hab : a < b) (hcb : c < b) (dir : Bool) :
    let t := genMarkovVieta k dir (a, b, c)
    IsGenMarkovTriple k t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.2 < t.2.1 := by
  cases dir
  · obtain ⟨ht, hp, _⟩ := markov_jump (markov_swap (markov_rotate h))
    dsimp [genMarkovVieta]
    have hx : b < (a ^ 2 + k * a * b + b ^ 2) / c := by
      by_contra hn
      have he : (a ^ 2 + k * a * b + b ^ 2) / c ≤ b := by omega
      have hm := Nat.mul_le_mul_right c he
      nlinarith only [hp, hm, Nat.mul_lt_mul_of_pos_left hcb h.2.1,
        Nat.zero_le (a ^ 2), Nat.zero_le (k * a * b)]
    exact ⟨ht, lt_trans hab hx, hx⟩
  · obtain ⟨ht, hp, _⟩ := markov_jump (markov_swap (markov_rotate (markov_rotate h)))
    dsimp [genMarkovVieta]
    have hx : b < (b ^ 2 + k * b * c + c ^ 2) / a := by
      by_contra hn
      have he : (b ^ 2 + k * b * c + c ^ 2) / a ≤ b := by omega
      have hm := Nat.mul_le_mul_right a he
      nlinarith only [hp, hm, Nat.mul_lt_mul_of_pos_left hab h.2.1,
        Nat.zero_le (c ^ 2), Nat.zero_le (k * b * c)]
    exact ⟨ht, hx, lt_trans hcb hx⟩

private theorem markov_descent {k a b c : ℕ} (h : IsGenMarkovTriple k a b c)
    (hac : a ≤ c) (hcb : c < b) :
    (a ^ 2 + k * a * c + c ^ 2) / b ≤ c := by
  obtain ⟨_, hp, hr⟩ := markov_jump h
  let d := (a ^ 2 + k * a * c + c ^ 2) / b
  have ha : (1 : ℤ) ≤ a := by exact_mod_cast h.1
  have hc : (0 : ℤ) < c := by exact_mod_cast h.2.2.1
  have hac' : (a : ℤ) ≤ c := by exact_mod_cast hac
  have hcb' : (c : ℤ) < b := by exact_mod_cast hcb
  have hp' : (d : ℤ) * b = (a : ℤ) ^ 2 + k * a * c + (c : ℤ) ^ 2 := by
    exact_mod_cast hp
  have hr' : (d : ℤ) + b + k * ((a : ℤ) + c) = (3 + 3 * (k : ℤ)) * a * c := by
    exact_mod_cast hr
  have hs : (a : ℤ) ^ 2 ≤ (c : ℤ) ^ 2 := by nlinarith
  have hk : (k : ℤ) * a * c ≤ (k : ℤ) * c * c := by
    nlinarith [mul_nonneg (Int.natCast_nonneg k) (mul_nonneg hc.le (sub_nonneg.mpr hac'))]
  have hm : (3 + 3 * (k : ℤ)) * (c : ℤ) ^ 2 ≤
      (3 + 3 * (k : ℤ)) * a * (c : ℤ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha)
      (mul_nonneg (by positivity : 0 ≤ 3 + 3 * (k : ℤ)) (sq_nonneg (c : ℤ)))]
  have hf : (a : ℤ) ^ 2 + ((k : ℤ) + 2) * (c : ℤ) ^ 2 + 2 * k * a * c ≤
      (3 + 3 * (k : ℤ)) * a * (c : ℤ) ^ 2 := by nlinarith
  have hid : ((c : ℤ) - b) * ((c : ℤ) - d) =
      (a : ℤ) ^ 2 + ((k : ℤ) + 2) * (c : ℤ) ^ 2 + 2 * k * a * c -
        (3 + 3 * (k : ℤ)) * a * (c : ℤ) ^ 2 := by
    linear_combination hp' - (c : ℤ) * hr'
  have hd : (d : ℤ) ≤ c := by
    by_contra hn
    have := mul_pos_of_neg_of_neg (by linarith : (c : ℤ) - b < 0) (by linarith : (c : ℤ) - d < 0)
    nlinarith
  exact_mod_cast hd

private theorem cohn_trace {k a : ℕ} {P : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnMatrix k P) (hp : P 0 1 = a) : P.trace = (3 + 3 * k) * a - k := by
  obtain ⟨_, n, hn, _, ht⟩ := h
  have he : n = a := by exact_mod_cast (hn.symm.trans hp)
  simpa only [he] using ht

private theorem det_add_cohnS (k : ℕ) (P : Matrix (Fin 2) (Fin 2) ℤ) :
    (P + genCohnS k).det = P.det + k * P.trace - (3 * (k : ℤ) ^ 2 + 3 * k) * P 0 1 +
      (k : ℤ) ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, genCohnS]
  ring

private theorem trace_adjugate_cohnS (k : ℕ) (P : Matrix (Fin 2) (Fin 2) ℤ) :
    (P.adjugate * genCohnS k).trace = k * P.trace -
      (3 * (k : ℤ) ^ 2 + 3 * k) * P 0 1 := by
  simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, genCohnS]
  ring

private theorem trace_adjugate_mul (P R : Matrix (Fin 2) (Fin 2) ℤ) :
    (P.adjugate * R).trace = P.trace * R.trace - (P * R).trace := by
  simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecMul,
    Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

private theorem markov_max_tie {k a c : ℕ} (h : IsGenMarkovTriple k a c c) (hac : a ≤ c) :
    a = 1 ∧ c = 1 := by
  have ha : (1 : ℤ) ≤ a := by exact_mod_cast h.1
  have hc : (1 : ℤ) ≤ c := by exact_mod_cast h.2.1
  have hac' : (a : ℤ) ≤ c := by exact_mod_cast hac
  have he : (a : ℤ) ^ 2 + ((k : ℤ) + 2) * (c : ℤ) ^ 2 + 2 * k * a * c =
      (3 + 3 * (k : ℤ)) * a * (c : ℤ) ^ 2 := by
    have he' := h.2.2.2
    have heZ : (a : ℤ) ^ 2 + (c : ℤ) ^ 2 + (c : ℤ) ^ 2 +
        k * ((c : ℤ) * c + (c : ℤ) * a + (a : ℤ) * c) =
          (3 + 3 * (k : ℤ)) * a * c * c := by exact_mod_cast he'
    linear_combination heZ
  have hs : (a : ℤ) ^ 2 ≤ (c : ℤ) ^ 2 := by nlinarith
  have hk : (k : ℤ) * a * c ≤ (k : ℤ) * c * c := by
    nlinarith [mul_nonneg (Int.natCast_nonneg k)
      (mul_nonneg (by linarith : (0 : ℤ) ≤ c) (sub_nonneg.mpr hac'))]
  have hle : (3 + 3 * (k : ℤ)) * a * (c : ℤ) ^ 2 ≤
      (3 + 3 * (k : ℤ)) * (c : ℤ) ^ 2 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by
    have hp : 0 < (3 + 3 * (k : ℤ)) * (c : ℤ) ^ 2 := by positivity
    have hm : (a : ℤ) * ((3 + 3 * (k : ℤ)) * (c : ℤ) ^ 2) ≤
        1 * ((3 + 3 * (k : ℤ)) * (c : ℤ) ^ 2) := by nlinarith only [hle]
    have : (a : ℤ) ≤ 1 := le_of_mul_le_mul_right hm hp
    omega
  have hkc : (k : ℤ) * c ≤ (k : ℤ) * (c : ℤ) ^ 2 := by
    nlinarith [mul_nonneg (Int.natCast_nonneg k)
      (mul_nonneg (by linarith : (0 : ℤ) ≤ c) (by linarith : 0 ≤ (c : ℤ) - 1))]
  have hc1 : (c : ℤ) = 1 := by rw [ha1] at he; nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hc1⟩

private theorem markov_eq_one_of_tied_max {k a b c : ℕ} (h : IsGenMarkovTriple k a b c)
    (hab : a ≤ b) (hcb : c ≤ b) (htie : a = b ∨ c = b) : a = 1 ∧ b = 1 ∧ c = 1 := by
  rcases htie with rfl | rfl
  · obtain ⟨hc, hb⟩ := markov_max_tie (markov_swap h) hcb
    exact ⟨hb, hb, hc⟩
  · obtain ⟨ha, hb⟩ := markov_max_tie h hab
    exact ⟨ha, hb, hb⟩

private theorem markov_descent_lt {k a b c : ℕ} (h : IsGenMarkovTriple k a b c)
    (hac : a < c) (hcb : c < b) : (a ^ 2 + k * a * c + c ^ 2) / b < c := by
  have hd := markov_descent h hac.le hcb
  obtain ⟨ht, _, _⟩ := markov_jump h
  by_contra hn
  have he : (a ^ 2 + k * a * c + c ^ 2) / b = c := by omega
  rw [he] at ht
  obtain ⟨ha, hc⟩ := markov_max_tie ht hac.le
  omega

private theorem markov_equal_endpoints {k a b : ℕ} (h : IsGenMarkovTriple k a b a)
    (hab : a < b) : a = 1 ∧ b = k + 2 := by
  obtain ⟨ht, _, _⟩ := markov_jump h
  have hd := markov_descent h le_rfl hab
  have ha := (markov_max_tie (markov_rotate ht) hd).2
  refine ⟨ha, ?_⟩
  subst a
  have he : (1 : ℤ) ^ 2 + (b : ℤ) ^ 2 + 1 ^ 2 +
      k * ((b : ℤ) * 1 + 1 * 1 + 1 * b) = (3 + 3 * (k : ℤ)) * 1 * b * 1 := by
    exact_mod_cast h.2.2.2
  have hf : ((b : ℤ) - 1) * ((b : ℤ) - (k + 2)) = 0 := by linear_combination he
  have hb : (b : ℤ) ≠ 1 := by exact_mod_cast (Nat.ne_of_gt hab)
  have := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hb)
  exact_mod_cast (sub_eq_zero.mp this)

private theorem markov_tree_vertex (k : ℕ) (w : List Bool) :
    let t := genMarkovTree k w
    IsGenMarkovTriple k t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.2 < t.2.1 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [genMarkovTree_nil]
    have hroot : IsGenMarkovTriple k 1 (k + 2) 1 := by
      have hjump := (markov_jump (isGenMarkovTriple_one_one_one k)).1
      have he : (1 ^ 2 + k * 1 * 1 + 1 ^ 2) / 1 = k + 2 := by
        simp
        omega
      exact he ▸ hjump
    exact ⟨hroot, show 1 < k + 2 by omega, show 1 < k + 2 by omega⟩
  | append_singleton w dir ih =>
    rw [genMarkovTree_append_singleton]
    generalize genMarkovTree k w = t at ih ⊢
    obtain ⟨a, b, c⟩ := t
    exact markov_child ih.1 ih.2.1 ih.2.2 dir

-- The product of the two middle roots gives the inverse jump by exact division.
private theorem markov_jump_back {k a b c : ℕ} (h : IsGenMarkovTriple k a b c) :
    let N := a ^ 2 + k * a * c + c ^ 2
    N / (N / b) = b := by
  obtain ⟨hjump, hprod, _⟩ := markov_jump h
  exact (congrArg (· / _) hprod.symm).trans (Nat.mul_div_cancel_left _ hjump.2.1)

-- The endpoint order decodes the last direction; jumping the middle recovers its parent.
private theorem markov_tree_last (k : ℕ) (w : List Bool) (dir : Bool) :
    let t := genMarkovTree k (w ++ [dir])
    let d := (t.1 ^ 2 + k * t.1 * t.2.2 + t.2.2 ^ 2) / t.2.1
    match dir with
    | false => t.1 < t.2.2 ∧ genMarkovTree k w = (t.1, t.2.2, d)
    | true => t.2.2 < t.1 ∧ genMarkovTree k w = (d, t.1, t.2.2) := by
  rw [genMarkovTree_append_singleton]
  have h := markov_tree_vertex k w
  generalize genMarkovTree k w = t at h ⊢
  obtain ⟨a, b, c⟩ := t
  cases dir with
  | false =>
    rw [genMarkovVieta_false]
    exact ⟨h.2.1, congrArg (fun x => (a, b, x)) (markov_jump_back
      (markov_swap (markov_rotate h.1))).symm⟩
  | true =>
    rw [genMarkovVieta_true]
    exact ⟨h.2.2, congrArg (fun x => (x, b, c)) (markov_jump_back
      (markov_swap (markov_rotate (markov_rotate h.1)))).symm⟩

private theorem markov_tree_once {k a b c : ℕ} (h : IsGenMarkovTriple k a b c)
    (hab : a < b) (hcb : c < b) : ∃! w, genMarkovTree k w = (a, b, c) := by
  induction b using Nat.strong_induction_on generalizing a c with
  | ind b ih =>
    rcases lt_trichotomy a c with hac | rfl | hca
    · have hjump := (markov_jump h).1
      obtain ⟨w, hw, huniq⟩ := ih c hcb (markov_swap (markov_rotate hjump)) hac
        (markov_descent_lt h hac hcb)
      refine ⟨w ++ [false], ?_, ?_⟩
      · dsimp only
        rw [genMarkovTree_append_singleton, hw, genMarkovVieta_false, markov_jump_back h]
      · intro v hv
        induction v using List.reverseRecOn with
        | nil =>
          rw [genMarkovTree_nil] at hv
          simp only [Prod.mk.injEq] at hv
          omega
        | append_singleton v dir _ =>
          have hlast := markov_tree_last k v dir
          dsimp only at hlast
          rw [hv] at hlast
          cases dir with
          | false => exact congrArg (· ++ [false]) (huniq _ hlast.2)
          | true => exact (lt_asymm hac hlast.1).elim
    · obtain ⟨rfl, rfl⟩ := markov_equal_endpoints h hab
      refine ⟨[], genMarkovTree_nil k, ?_⟩
      intro v hv
      induction v using List.reverseRecOn with
      | nil => rfl
      | append_singleton v dir _ =>
        have hlast := markov_tree_last k v dir
        dsimp only at hlast
        rw [hv] at hlast
        cases dir <;> exact (lt_irrefl _ hlast.1).elim
    · let d := (a ^ 2 + k * a * c + c ^ 2) / b
      have hsym : (c ^ 2 + k * c * a + a ^ 2) / b = d := by
        dsimp only [d]
        congr 1
        ring
      have hd : d < a := by
        simpa only [hsym] using markov_descent_lt (markov_swap h) hca hab
      have hjump := (markov_jump h).1
      obtain ⟨w, hw, huniq⟩ := ih a hab (markov_rotate (markov_swap hjump)) hd hca
      refine ⟨w ++ [true], ?_, ?_⟩
      · dsimp only
        rw [genMarkovTree_append_singleton, hw, genMarkovVieta_true, markov_jump_back h]
      · intro v hv
        induction v using List.reverseRecOn with
        | nil =>
          rw [genMarkovTree_nil] at hv
          simp only [Prod.mk.injEq] at hv
          omega
        | append_singleton v dir _ =>
          have hlast := markov_tree_last k v dir
          dsimp only at hlast
          rw [hv] at hlast
          cases dir with
          | false => exact (lt_asymm hca hlast.1).elim
          | true => exact congrArg (· ++ [true]) (huniq _ hlast.2)

/-- **Vertices of the generalized Markov tree.** For every natural number $k$, every vertex of
the $k$-generalized Markov tree $MT(k)$ is a $k$-generalized Markov triple, and for every
$k$-generalized Markov triple $(a, b, c)$ with $a < b$ and $c < b$ there is exactly one path $w$
such that the vertex of $MT(k)$ at $w$ is $(a, b, c)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 2.2. -/
public theorem genMarkovTree_isGenMarkovTriple_and_once (k : ℕ) :
    (∀ w, IsGenMarkovTriple k (genMarkovTree k w).1 (genMarkovTree k w).2.1
      (genMarkovTree k w).2.2) ∧
    ∀ a b c, IsGenMarkovTriple k a b c → a < b → c < b → ∃! w, genMarkovTree k w = (a, b, c) :=
  ⟨fun w => (markov_tree_vertex k w).1, fun _ _ _ => markov_tree_once⟩

/-- **Vertices of the second generalized Markov tree.** For a natural number $k$, let $SMT(k)$
be the tree obtained from the $k$-generalized Markov tree $MT(k)$ by replacing each vertex
$(a, b, c)$ with the integer triple $((3 + 3k)a - k, (3 + 3k)b - k, (3 + 3k)c - k)$. Every vertex
of $SMT(k)$ is an induced solution of the $k$-generalized second Markov equation, and for every
induced solution $(a, b, c)$ with $a < b$ and $c < b$ there is exactly one path $w$ such that the
vertex of $SMT(k)$ at $w$ is $(a, b, c)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 2.8. -/
public theorem genSecondMarkovTree_induced_and_once (k : ℕ) :
    (∀ w, IsInducedGenSecondMarkovSolution k ((3 + 3 * k) * ((genMarkovTree k w).1 : ℤ) - k)
      ((3 + 3 * k) * ((genMarkovTree k w).2.1 : ℤ) - k)
      ((3 + 3 * k) * ((genMarkovTree k w).2.2 : ℤ) - k)) ∧
    ∀ a b c, IsInducedGenSecondMarkovSolution k a b c → a < b → c < b →
      ∃! w, ((3 + 3 * k) * ((genMarkovTree k w).1 : ℤ) - k,
        (3 + 3 * k) * ((genMarkovTree k w).2.1 : ℤ) - k,
        (3 + 3 * k) * ((genMarkovTree k w).2.2 : ℤ) - k) = (a, b, c) := by
  let s : ℤ := 3 + 3 * (k : ℤ)
  let f (x : ℤ) : ℤ := s * x - k
  have hs : 0 < s := by dsimp [s]; positivity
  have hf : StrictMono f := fun _ _ h => sub_lt_sub_right (mul_lt_mul_of_pos_left h hs) _
  have hpos (x : ℕ) (hx : 0 < x) : 0 < f x := by
    have hx' : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hx
    exact lt_of_lt_of_le (by dsimp [f, s]; omega) (hf.monotone hx')
  have hdvd (x : ℤ) : s ∣ f x + k := ⟨x, by simp [f]⟩
  have hpreimage (a : ℤ) (ha : 0 < a) (hd : s ∣ a + k) :
      ∃ x : ℕ, 0 < x ∧ f x = a := by
    obtain ⟨z, hz⟩ := hd
    have hmul : 0 < s * z := by rw [← hz]; positivity
    have hz' : 0 < z := pos_of_mul_pos_right hmul hs.le
    refine ⟨z.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hz'.le]
    exact sub_eq_of_eq_add hz.symm
  have heq (x y z : ℕ) :
      x ^ 2 + y ^ 2 + z ^ 2 + k * (y * z + z * x + x * y) = (3 + 3 * k) * x * y * z ↔
      f x ^ 2 + f y ^ 2 + f z ^ 2 + ((k : ℤ) ^ 2 + 2 * k) * (f x + f y + f z) +
          2 * (k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 = f x * f y * f z := by
    have h := genMarkov_iff_genSecondMarkov k (x : ℚ) (y : ℚ) (z : ℚ)
    dsimp only at h
    dsimp only [f, s]
    constructor
    · intro h₁
      have h₂ := h.mp (by exact_mod_cast h₁)
      exact_mod_cast h₂
    · intro h₂
      have h₁ := h.mpr (by exact_mod_cast h₂)
      exact_mod_cast h₁
  obtain ⟨hvertices, honce⟩ := genMarkovTree_isGenMarkovTriple_and_once k
  constructor
  · intro w
    obtain ⟨ha, hb, hc, h⟩ := isGenMarkovTriple_iff.mp (hvertices w)
    exact isInducedGenSecondMarkovSolution_iff.mpr
      ⟨hpos _ ha, hpos _ hb, hpos _ hc, (heq _ _ _).mp h, hdvd _, hdvd _, hdvd _⟩
  · intro a b c habc hab hcb
    obtain ⟨ha, hb, hc, h, hda, hdb, hdc⟩ := isInducedGenSecondMarkovSolution_iff.mp habc
    obtain ⟨x, hx, rfl⟩ := hpreimage a ha hda
    obtain ⟨y, hy, rfl⟩ := hpreimage b hb hdb
    obtain ⟨z, hz, rfl⟩ := hpreimage c hc hdc
    have hxyz := isGenMarkovTriple_iff.mpr ⟨hx, hy, hz, (heq x y z).mpr h⟩
    have hxy : x < y := by exact_mod_cast hf.lt_iff_lt.mp hab
    have hzy : z < y := by exact_mod_cast hf.lt_iff_lt.mp hcb
    obtain ⟨w, hw, huniq⟩ := honce x y z hxyz hxy hzy
    let g (u : ℕ) : ℤ := f u
    let F := Prod.map g (Prod.map g g)
    have hg : Function.Injective g := by
      intro u v huv
      exact_mod_cast hf.injective huv
    have hF : Function.Injective F :=
      Prod.map_injective.mpr ⟨hg, Prod.map_injective.mpr ⟨hg, hg⟩⟩
    refine ⟨w, congrArg F hw, ?_⟩
    intro v hv
    exact huniq v (hF hv)

/-- **Generalized Markov triples in the wide Markov tree.** Let $k$ be a natural number. Every
vertex of the wide $k$-generalized Markov tree $\mathrm{WMT}(k)$ is a $k$-generalized Markov
triple. Moreover, every $k$-generalized Markov triple $(a, b, c)$ with $a < b$ and $c < b$ is
the vertex of $\mathrm{WMT}(k)$ at exactly one path that starts with a left step, and at exactly
one path that starts with a right step.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 2.1 (citing Gyoda and
Matsushita, Theorem 1). -/
public theorem wideGenMarkovTree_isGenMarkovTriple_and_twice (k : ℕ) :
    (∀ w, IsGenMarkovTriple k (wideGenMarkovTree k w).1 (wideGenMarkovTree k w).2.1
      (wideGenMarkovTree k w).2.2) ∧
    ∀ a b c, IsGenMarkovTriple k a b c → a < b → c < b →
      (∃! w, wideGenMarkovTree k (false :: w) = (a, b, c)) ∧
        ∃! w, wideGenMarkovTree k (true :: w) = (a, b, c) := by
  obtain ⟨hvertices, hunique⟩ := genMarkovTree_isGenMarkovTriple_and_once k
  constructor
  · intro w
    cases w with
    | nil =>
      rw [wideGenMarkovTree_nil]
      exact isGenMarkovTriple_one_one_one k
    | cons d w =>
      rw [wideGenMarkovTree_cons]
      exact hvertices w
  · intro a b c h hab hcb
    have hw := hunique a b c h hab hcb
    constructor <;> simpa only [wideGenMarkovTree_cons] using hw

private theorem cohn_root {k : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R 1 (k + 2) 1) :
    genCohnTree k (P 0 0) [] = (P, Q, R) := by
  obtain ⟨hP, _, hR, hQ, hp, hq, hr, _⟩ := h
  have tp := cohn_trace hP hp
  have tr := cohn_trace hR hr
  have dp := hP.1
  have dr := hR.1
  have hentry : (k : ℤ) + 2 = P 0 0 + R 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, genCohnS, hp, hr, hq] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hQ
  simp only [Matrix.det_fin_two, hp, hr] at dp dr
  simp only [Matrix.trace_fin_two] at tp tr
  norm_num only [Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, mul_one, one_mul] at dp dr tp tr hp hr
  have heR : R 0 0 = k + P 0 0 + 1 := by linarith
  have heP : P 1 1 = -P 0 0 + 2 * k + 3 := by linarith
  have heR11 : R 1 1 = k - P 0 0 + 2 := by linarith
  rw [heP] at dp
  rw [heR, heR11] at dr
  have hP1 : P = genCohnP1 k (P 0 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [genCohnP1] <;> nlinarith only [heP, dp, hp]
  have hR1 : R = genCohnQ1 k (P 0 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [genCohnQ1] <;>
      nlinarith only [heR11, dr, hr, heR]
  simp only [genCohnTree, wideGenCohnTree, genCohnPath, List.foldl_cons, List.foldl_nil,
    genCohnStep]
  rw [← hP1, ← hR1, ← hQ]

private theorem cohn_left_parent {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    let d := (a ^ 2 + k * a * c + c ^ 2) / b
    let X := P.adjugate * (R + genCohnS k)
    IsGenCohnTriple k P R X a c d ∧ genCohnStep k false (P, R, X) = (P, Q, R) := by
  intro d X
  obtain ⟨hP, hQ, hR, he, hp, hq, hr, ht⟩ := h
  obtain ⟨hd, _, hs⟩ := markov_jump ht
  have tp := cohn_trace hP hp
  have tq := cohn_trace hQ hq
  have tr := cohn_trace hR hr
  have hsZ : (d : ℤ) + b + k * ((a : ℤ) + c) = (3 + 3 * (k : ℤ)) * a * c := by
    exact_mod_cast hs
  have hprod : P * R = Q + genCohnS k := (eq_sub_iff_add_eq.mp he).symm
  have hrel : R = P * X - genCohnS k := by
    dsimp only [X]
    rw [← mul_assoc, Matrix.mul_adjugate, hP.1, one_smul, one_mul, add_sub_cancel_right]
  have hx : X 0 1 = d := by
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hprod
    simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hr, hq, genCohnS] at hentry
    simp only [Matrix.trace_fin_two] at tp
    dsimp only [X]
    simp [Matrix.adjugate_fin_two, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail,
      genCohnS, hp, hr]
    linear_combination (c : ℤ) * tp - hentry - hsZ
  have dx : X.det = 1 := by
    dsimp only [X]
    rw [Matrix.det_mul, Matrix.det_adjugate, hP.1, one_pow, one_mul, det_add_cohnS,
      hR.1, tr, hr]
    ring
  have tx : X.trace = (3 + 3 * k) * d - k := by
    dsimp only [X]
    rw [mul_add, Matrix.trace_add, trace_adjugate_mul, trace_adjugate_cohnS, hprod,
      Matrix.trace_add, tp, tq, tr, hp]
    simp only [genCohnS, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination -(3 + 3 * (k : ℤ)) * hsZ
  refine ⟨⟨hP, hR, ⟨dx, d, hx, ⟨a, c, hd⟩, tx⟩, hrel, hp, hr, hx, ?_⟩, ?_⟩
  · exact markov_swap (markov_rotate hd)
  · simp only [genCohnStep]
    rw [← he]

private theorem cohn_right_parent {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    let d := (a ^ 2 + k * a * c + c ^ 2) / b
    let X := (P + genCohnS k) * R.adjugate
    IsGenCohnTriple k X P R d a c ∧ genCohnStep k true (X, P, R) = (P, Q, R) := by
  intro d X
  obtain ⟨hP, hQ, hR, he, hp, hq, hr, ht⟩ := h
  obtain ⟨hd, _, hs⟩ := markov_jump ht
  have tp := cohn_trace hP hp
  have tq := cohn_trace hQ hq
  have tr := cohn_trace hR hr
  have hsZ : (d : ℤ) + b + k * ((a : ℤ) + c) = (3 + 3 * (k : ℤ)) * a * c := by
    exact_mod_cast hs
  have hprod : P * R = Q + genCohnS k := (eq_sub_iff_add_eq.mp he).symm
  have hrel : P = X * R - genCohnS k := by
    dsimp only [X]
    rw [mul_assoc, Matrix.adjugate_mul, hR.1, one_smul, mul_one, add_sub_cancel_right]
  have hx : X 0 1 = d := by
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hprod
    simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hr, hq, genCohnS] at hentry
    simp only [Matrix.trace_fin_two] at tr
    dsimp only [X]
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, genCohnS, hp, hr]
    linear_combination (a : ℤ) * tr - hentry - hsZ
  have dx : X.det = 1 := by
    dsimp only [X]
    rw [Matrix.det_mul, Matrix.det_adjugate, hR.1, one_pow, mul_one, det_add_cohnS,
      hP.1, tp, hp]
    ring
  have tx : X.trace = (3 + 3 * k) * d - k := by
    dsimp only [X]
    rw [Matrix.trace_mul_comm, mul_add, Matrix.trace_add, trace_adjugate_mul,
      trace_adjugate_cohnS, Matrix.trace_mul_comm R P, hprod, Matrix.trace_add,
      tp, tq, tr, hr]
    simp only [genCohnS, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination -(3 + 3 * (k : ℤ)) * hsZ
  refine ⟨⟨⟨dx, d, hx, ⟨a, c, hd⟩, tx⟩, hP, hR, hrel, hx, hp, hr, ?_⟩, ?_⟩
  · exact markov_rotate (markov_swap hd)
  · simp only [genCohnStep]
    rw [← he]

/-- **Parent triples of a generalized Cohn triple.** Let $k$ be a natural number and let $S$ be
the integer matrix with rows $(k, 0)$ and $(3k^2 + 3k, k)$. Let $(P, Q, R)$ be a $k$-generalized
Cohn triple associated with $(a, b, c)$, and let $b' = \lfloor (a^2 + kac + c^2)/b \rfloor$. Then
$(P, R, P^{-1}(R + S))$ is a $k$-generalized Cohn triple associated with $(a, c, b')$, and
$((P + S)R^{-1}, P, R)$ is a $k$-generalized Cohn triple associated with $(b', a, c)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Lemma 3.11. -/
public theorem IsGenCohnTriple.parent {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    IsGenCohnTriple k P R (P⁻¹ * (R + genCohnS k)) a c ((a ^ 2 + k * a * c + c ^ 2) / b) ∧
      IsGenCohnTriple k ((P + genCohnS k) * R⁻¹) P R ((a ^ 2 + k * a * c + c ^ 2) / b) a c := by
  have hPinv : P⁻¹ = P.adjugate := by
    rw [Matrix.inv_def, h.1.1, Ring.inverse_one, one_smul]
  have hRinv : R⁻¹ = R.adjugate := by
    rw [Matrix.inv_def, h.2.2.1.1, Ring.inverse_one, one_smul]
  rw [hPinv, hRinv]
  exact ⟨(cohn_left_parent h).1, (cohn_right_parent h).1⟩

private theorem det_sub_cohnS (k : ℕ) (P : Matrix (Fin 2) (Fin 2) ℤ) :
    (P - genCohnS k).det = P.det - k * P.trace +
      (3 * (k : ℤ) ^ 2 + 3 * k) * P 0 1 + (k : ℤ) ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, genCohnS]
  ring

private theorem cohn_left_child {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    let e := (a ^ 2 + k * a * b + b ^ 2) / c
    IsGenCohnTriple k P (P * Q - genCohnS k) Q a e b := by
  intro e
  obtain ⟨hP, hQ, hR, he, hp, hq, hr, ht⟩ := h
  obtain ⟨hm, _, hs⟩ := markov_jump (markov_swap (markov_rotate ht))
  have tp := cohn_trace hP hp
  have tq := cohn_trace hQ hq
  have tr := cohn_trace hR hr
  have hsZ : (e : ℤ) + c + k * ((a : ℤ) + b) = (3 + 3 * (k : ℤ)) * a * b := by
    exact_mod_cast hs
  have hprod : P * R = Q + genCohnS k := (eq_sub_iff_add_eq.mp he).symm
  have hch : P * P = P.trace • P - 1 := by
    simpa only [pow_two] using
      SpecialLinearGroupTrace.sq_eq_trace_smul_sub_one ⟨P, hP.1⟩
  have hnew : P * Q = P.trace • (Q + genCohnS k) - R - P * genCohnS k := by
    rw [he, mul_sub, ← mul_assoc, hch, sub_mul, Matrix.smul_mul, one_mul, hprod]
    simp
  have hx : (P * Q - genCohnS k) 0 1 = e := by
    rw [hnew]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, genCohnS, hp, hq, hr, tp]
    linear_combination -hsZ
  have hi : P.adjugate * Q = R - P.adjugate * genCohnS k := by
    rw [he, mul_sub, ← mul_assoc, Matrix.adjugate_mul, hP.1, one_smul, one_mul]
  have tn : (P * Q - genCohnS k).trace = (3 + 3 * k) * e - k := by
    have hc := trace_adjugate_mul P Q
    rw [hi, Matrix.trace_sub, trace_adjugate_cohnS, tp, tq, tr, hp] at hc
    rw [Matrix.trace_sub]
    have ts : (genCohnS k).trace = (k : ℤ) + k := by simp [genCohnS, Matrix.trace_fin_two]
    rw [ts]
    linear_combination hc - (3 + 3 * (k : ℤ)) * hsZ
  have dn : (P * Q - genCohnS k).det = 1 := by
    have hsdet : (P * Q - genCohnS k).det = (P * Q).det - k * (P * Q).trace +
        (3 * (k : ℤ) ^ 2 + 3 * k) * (P * Q) 0 1 + (k : ℤ) ^ 2 := det_sub_cohnS k (P * Q)
    have hntrace : (P * Q).trace = (3 + 3 * k) * e + k := by
      rw [Matrix.trace_sub] at tn
      have ts : (genCohnS k).trace = (k : ℤ) + k := by simp [genCohnS, Matrix.trace_fin_two]
      rw [ts] at tn
      linarith
    have hnentry : (P * Q) 0 1 = e := by simpa [genCohnS] using hx
    rw [hsdet, Matrix.det_mul, hP.1, hQ.1, hntrace, hnentry]
    ring
  exact ⟨hP, ⟨dn, e, hx, ⟨a, b, hm⟩, tn⟩, hQ, rfl, hp, hx, hq, hm⟩

private def cohnFlip (P : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![P 1 1, P 0 1; P 1 0, P 0 0]

private theorem cohnFlip_invol (P : Matrix (Fin 2) (Fin 2) ℤ) :
    cohnFlip (cohnFlip P) = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem cohnFlip_mul (P Q : Matrix (Fin 2) (Fin 2) ℤ) :
    cohnFlip (P * Q) = cohnFlip Q * cohnFlip P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cohnFlip, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem cohnFlip_sub (P Q : Matrix (Fin 2) (Fin 2) ℤ) :
    cohnFlip (P - Q) = cohnFlip P - cohnFlip Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem cohnFlip_S (k : ℕ) : cohnFlip (genCohnS k) = genCohnS k := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem cohn_flip {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    IsGenCohnTriple k (cohnFlip R) (cohnFlip Q) (cohnFlip P) c b a := by
  have hm : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, IsGenCohnMatrix k M →
      IsGenCohnMatrix k (cohnFlip M) := by
    intro M hM
    obtain ⟨hd, n, hn, ht, htr⟩ := hM
    refine ⟨?_, n, hn, ht, ?_⟩
    · simpa [cohnFlip, Matrix.det_fin_two, mul_comm] using hd
    · simpa [cohnFlip, Matrix.trace_fin_two, add_comm] using htr
  obtain ⟨hP, hQ, hR, he, hp, hq, hr, ht⟩ := h
  refine ⟨hm R hR, hm Q hQ, hm P hP, ?_, hr, hq, hp, markov_swap ht⟩
  rw [he, cohnFlip_sub, cohnFlip_mul, cohnFlip_S]

private theorem cohn_right_child {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    IsGenCohnTriple k Q (Q * R - genCohnS k) R b
      ((b ^ 2 + k * b * c + c ^ 2) / a) c := by
  have he : (c ^ 2 + k * c * b + b ^ 2) / a = (b ^ 2 + k * b * c + c ^ 2) / a := by
    congr 1
    ring
  simpa only [cohnFlip_invol, cohnFlip_sub, cohnFlip_mul, cohnFlip_S, he] using
    cohn_flip (cohn_left_child (cohn_flip h))

/-- **Children of a generalized Cohn triple.** Let $k$ be a natural number, let $S$ be the integer
matrix with rows $(k, 0)$ and $(3k^2 + 3k, k)$, and let $(P, Q, R)$ be a $k$-generalized Cohn
triple associated with $(a, b, c)$. Then $(P, PQ - S, Q)$ is a $k$-generalized Cohn triple
associated with $(a, \lfloor (a^2 + kab + b^2)/c \rfloor, b)$, and $(Q, QR - S, R)$ is a
$k$-generalized Cohn triple associated with $(b, \lfloor (b^2 + kbc + c^2)/a \rfloor, c)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 3.5. -/
public theorem IsGenCohnTriple.step {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    IsGenCohnTriple k P (P * Q - genCohnS k) Q a ((a ^ 2 + k * a * b + b ^ 2) / c) b ∧
      IsGenCohnTriple k Q (Q * R - genCohnS k) R b ((b ^ 2 + k * b * c + c ^ 2) / a) c :=
  ⟨cohn_left_child h, cohn_right_child h⟩

private def CohnVertex (k : ℕ)
    (T : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ a b c : ℕ, IsGenCohnTriple k T.1 T.2.1 T.2.2 a b c ∧ a < b ∧ c < b

private theorem CohnVertex.step {k : ℕ}
    {T : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ}
    (h : CohnVertex k T) (dir : Bool) : CohnVertex k (genCohnStep k dir T) := by
  obtain ⟨P, Q, R⟩ := T
  obtain ⟨a, b, c, ht, hab, hcb⟩ := h
  have hg := markov_child ht.2.2.2.2.2.2.2 hab hcb dir
  cases dir
  · exact ⟨a, _, b, cohn_left_child ht, hg.2⟩
  · exact ⟨b, _, c, cohn_right_child ht, hg.2⟩

private theorem cohn_wide_root (k : ℕ) (ℓ : ℤ) :
    IsGenCohnTriple k (genCohnP1 k ℓ) (genCohnQ1 k ℓ) (genCohnR1 k ℓ) 1 1 1 := by
  have hn : IsGenMarkovNumber k 1 := ⟨1, 1, isGenMarkovTriple_one_one_one k⟩
  have hP : IsGenCohnMatrix k (genCohnP1 k ℓ) := by
    refine ⟨?_, 1, rfl, hn, ?_⟩ <;>
      simp [genCohnP1, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring
  have hQ : IsGenCohnMatrix k (genCohnQ1 k ℓ) := by
    refine ⟨?_, 1, rfl, hn, ?_⟩ <;>
      simp [genCohnQ1, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring
  have hR : IsGenCohnMatrix k (genCohnR1 k ℓ) := by
    refine ⟨?_, 1, rfl, hn, ?_⟩ <;>
      simp [genCohnR1, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring
  refine ⟨hP, hQ, hR, ?_, rfl, rfl, rfl, isGenMarkovTriple_one_one_one k⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [genCohnP1, genCohnQ1, genCohnR1, genCohnS] <;>
      ring

/-- **Generalized Cohn triples associated with $(1, 1, 1)$.** Let $k$ be a natural number.
For an integer $\ell$, let $P_{1;\ell}$ be the integer matrix with rows $(\ell, 1)$ and
$(-\ell^2 + 2k\ell + 3\ell - 1, -\ell + 2k + 3)$, let $Q_{1;\ell}$ be the one with rows
$(k + \ell + 1, 1)$ and $(k^2 - \ell^2 + 3k + \ell + 1, k - \ell + 2)$, and let $R_{1;\ell}$ be
the one with rows $(2k + \ell + 2, 1)$ and $(-\ell^2 - 2k\ell + 2k - \ell + 1, -\ell + 1)$.
Then for every integer $\ell$, $(P_{1;\ell}, Q_{1;\ell}, R_{1;\ell})$ is a $k$-generalized Cohn
triple associated with $(1, 1, 1)$. Conversely, if $(P, Q, R)$ is a $k$-generalized Cohn triple
associated with $(1, 1, 1)$, then there is an integer $\ell$ with $P = P_{1;\ell}$,
$Q = Q_{1;\ell}$ and $R = R_{1;\ell}$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 3.4. -/
public theorem isGenCohnTriple_one_iff (k : ℕ) :
    (∀ ℓ, IsGenCohnTriple k (genCohnP1 k ℓ) (genCohnQ1 k ℓ) (genCohnR1 k ℓ) 1 1 1) ∧
    ∀ P Q R, IsGenCohnTriple k P Q R 1 1 1 →
      ∃ ℓ, P = genCohnP1 k ℓ ∧ Q = genCohnQ1 k ℓ ∧ R = genCohnR1 k ℓ := by
  refine ⟨cohn_wide_root k, ?_⟩
  intro P Q R h
  -- Each child lies over $(1,k+2,1)$, where `cohn_root` already determines the entries.
  have hb : (1 ^ 2 + k * 1 * 1 + 1 ^ 2) / (1 : ℕ) = k + 2 := by
    simp only [one_pow, mul_one, Nat.div_one]
    omega
  obtain ⟨hl, hr⟩ := h.step
  rw [hb] at hl hr
  have hleft := cohn_root hl
  have hright := cohn_root hr
  have hP : P = genCohnP1 k (P 0 0) := (congrArg Prod.fst hleft).symm
  have hQ : Q = genCohnQ1 k (P 0 0) := (congrArg (fun T => T.2.2) hleft).symm
  have hR : R = genCohnQ1 k (Q 0 0) := (congrArg (fun T => T.2.2) hright).symm
  have hℓ : Q 0 0 = (k : ℤ) + P 0 0 + 1 := congrArg (fun M => M 0 0) hQ
  refine ⟨P 0 0, hP, hQ, hR.trans ?_⟩
  rw [hℓ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genCohnQ1, genCohnR1] <;> ring

/-!
## Association of the wide Cohn and Markov trees

For natural $k$ and integer $\ell$, the Cohn and Markov vertices at the same path are associated.
Every $k$-generalized Markov triple $(a,b,c)$ with $a \le b$ and $c \le b$ has an associated
Cohn triple. The proof uses the root and child computations and narrow Markov tree reachability.
Conversely, every $k$-generalized Cohn triple associated with $(a,b,c)$ with $a \le b$ and
$c \le b$ occurs in some wide tree. With a strict middle maximum, use the classification in
`IsGenCohnTriple.existsUnique_mem_genCohnTree`; at a tied maximum, the Markov triple is
$(1,1,1)$ and `isGenCohnTriple_one_iff` identifies the Cohn triple.

## References

* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, pp. 1–27, Corollary 3.9 (p. 13).
  The root and child results are Proposition 3.4 (p. 10) and Theorem 3.5 (statement on p. 10,
  proof on pp. 11–12); numerical reachability is Corollary 2.2 (p. 7).
  https://math.colgate.edu/~integers/aa91/aa91.pdf#page=13
* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 3.10 (statement on p. 13,
  proof on pp. 14–15). The Lean proof uses Propositions 3.4 and 3.17, rather than repeating the
  descent argument of Lemma 3.11 and the proof of Proposition 3.10.
-/

/-- **Vertices of the wide generalized Cohn tree are generalized Cohn triples.** Let $k$ be a
natural number. For every integer $\ell$ and every path $w$, the vertex of the wide
$k$-generalized Cohn tree $\mathrm{WGCT}(k, \ell)$ at $w$ is a $k$-generalized Cohn triple
associated with the vertex of the wide $k$-generalized Markov tree $\mathrm{WMT}(k)$ at $w$.
Moreover, every $k$-generalized Markov triple $(a, b, c)$ with $a \le b$ and $c \le b$ has an
associated $k$-generalized Cohn triple.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 3.9. -/
public theorem wideGenCohnTree_isGenCohnTriple (k : ℕ) (ℓ : ℤ) :
    (∀ w, IsGenCohnTriple k (wideGenCohnTree k ℓ w).1 (wideGenCohnTree k ℓ w).2.1
      (wideGenCohnTree k ℓ w).2.2 (wideGenMarkovTree k w).1 (wideGenMarkovTree k w).2.1
      (wideGenMarkovTree k w).2.2) ∧
    ∀ a b c, IsGenMarkovTriple k a b c → a ≤ b → c ≤ b → ∃ P Q R, IsGenCohnTriple k P Q R a b c
    := by
  have hroot := (isGenCohnTriple_one_iff k).1 ℓ
  have htree (w : List Bool) :
      IsGenCohnTriple k (wideGenCohnTree k ℓ w).1 (wideGenCohnTree k ℓ w).2.1
        (wideGenCohnTree k ℓ w).2.2 (wideGenMarkovTree k w).1 (wideGenMarkovTree k w).2.1
        (wideGenMarkovTree k w).2.2 := by
    induction w using List.reverseRecOn with
    | nil =>
      rw [wideGenCohnTree_nil]
      exact hroot
    | append_singleton w dir ih =>
      rw [wideGenCohnTree_append_singleton, wideGenMarkovTree_append_singleton]
      generalize wideGenCohnTree k ℓ w = T at ih ⊢
      generalize wideGenMarkovTree k w = U at ih ⊢
      obtain ⟨P, Q, R⟩ := T
      obtain ⟨a, b, c⟩ := U
      cases dir with
      | false =>
        simpa only [genCohnStep_false, genMarkovVieta_false] using ih.step.1
      | true =>
        simpa only [genCohnStep_true, genMarkovVieta_true] using ih.step.2
  refine ⟨htree, ?_⟩
  intro a b c h hab hcb
  by_cases htie : a = b ∨ c = b
  · obtain ⟨rfl, rfl, rfl⟩ := markov_eq_one_of_tied_max h hab hcb htie
    exact ⟨_, _, _, hroot⟩
  obtain ⟨w, hw, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2 a b c h
    (lt_of_le_of_ne hab (fun ha ↦ htie (Or.inl ha)))
    (lt_of_le_of_ne hcb (fun hc ↦ htie (Or.inr hc)))
  have hw' : wideGenMarkovTree k (false :: w) = (a, b, c) := hw
  have ht := htree (false :: w)
  rw [hw'] at ht
  exact ⟨_, _, _, ht⟩

/-- **The root of the generalized Cohn tree is a Cohn triple.** For any natural $k$ and
integer $\ell$, the root at the empty path is associated with $(1,k+2,1)$. -/
public theorem genCohnTree_nil_isGenCohnTriple (k : ℕ) (ℓ : ℤ) :
    IsGenCohnTriple k (genCohnTree k ℓ []).1 (genCohnTree k ℓ []).2.1 (genCohnTree k ℓ []).2.2
      1 (k + 2) 1 := by
  have hroot := cohn_left_child (cohn_wide_root k ℓ)
  simpa [genCohnTree_foldl, genCohnP1, genCohnQ1, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using hroot

private theorem cohn_tree_vertex (k : ℕ) (ℓ : ℤ) (w : List Bool) :
    CohnVertex k (genCohnTree k ℓ w) := by
  have hroot : CohnVertex k (genCohnTree k ℓ []) :=
    ⟨1, k + 2, 1, genCohnTree_nil_isGenCohnTriple k ℓ, by omega, by omega⟩
  rw [genCohnTree_foldl k ℓ []] at hroot
  rw [genCohnTree_foldl]
  exact w.foldlRecOn _ hroot fun _ h dir _ => h.step dir

private theorem cohn_tree_append (k : ℕ) (ℓ : ℤ) (w : List Bool) (dir : Bool) :
    genCohnTree k ℓ (w ++ [dir]) = genCohnStep k dir (genCohnTree k ℓ w) := by
  simp [genCohnTree, wideGenCohnTree, genCohnPath, List.foldl_append]

private def cohnIndex (M : Matrix (Fin 2) (Fin 2) ℤ) : ℚ := (M 0 0 : ℚ) / (M 0 1 : ℚ)

private theorem cohn_index_cross_sub {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    Q 0 0 * P 0 1 - P 0 0 * Q 0 1 = R 0 1 + k * Q 0 1 ∧
      R 0 0 * Q 0 1 - Q 0 0 * R 0 1 = P 0 1 + k * R 0 1 := by
  obtain ⟨hP, hQ, hR, he, hp, hq, _, _⟩ := h
  have hprod : P * R = Q + genCohnS k := (eq_sub_iff_add_eq.mp he).symm
  have hleft : P.adjugate * (Q + genCohnS k) = R := by
    rw [← hprod, ← mul_assoc, Matrix.adjugate_mul, hP.det_eq_one, one_smul, one_mul]
  have hright : (Q + genCohnS k) * R.adjugate = P := by
    rw [← hprod, mul_assoc, Matrix.mul_adjugate, hR.det_eq_one, one_smul, mul_one]
  have hl : P 1 1 * Q 0 1 - P 0 1 * (Q 1 1 + k) = R 0 1 := by
    simpa [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, genCohnS_apply,
      sub_eq_add_neg] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hleft
  have hh : -((Q 0 0 + k) * R 0 1) + Q 0 1 * R 0 0 = P 0 1 := by
    simpa [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, genCohnS_apply]
      using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hright
  have tp := cohn_trace hP hp
  have tq := cohn_trace hQ hq
  rw [← hp, Matrix.trace_fin_two] at tp
  rw [← hq, Matrix.trace_fin_two] at tq
  have hl' : Q 0 0 * P 0 1 - P 0 0 * Q 0 1 = R 0 1 + k * Q 0 1 := by
    linear_combination (P 0 1) * tq - (Q 0 1) * tp + hl
  have hr' : R 0 0 * Q 0 1 - Q 0 0 * R 0 1 = P 0 1 + k * R 0 1 := by
    linear_combination hh
  exact ⟨hl', hr'⟩

private theorem cohn_index_order {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    cohnIndex P < cohnIndex Q ∧ cohnIndex Q < cohnIndex R := by
  obtain ⟨hl', hr'⟩ := cohn_index_cross_sub h
  obtain ⟨_, _, _, _, hp, hq, hr, ht⟩ := h
  obtain ⟨ha₀, hb₀, hc₀, _⟩ := isGenMarkovTriple_iff.mp ht
  have ha : 0 < P 0 1 := hp ▸ (by exact_mod_cast ha₀ : (0 : ℤ) < a)
  have hb : 0 < Q 0 1 := hq ▸ (by exact_mod_cast hb₀ : (0 : ℤ) < b)
  have hc : 0 < R 0 1 := hr ▸ (by exact_mod_cast hc₀ : (0 : ℤ) < c)
  have hk : 0 ≤ (k : ℤ) := Int.natCast_nonneg k
  have pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M 0 1) : 0 < (M 0 1 : ℚ) := by
    exact_mod_cast hM
  constructor
  · apply (div_lt_div_iff₀ (pos ha) (pos hb)).mpr
    exact_mod_cast (sub_pos.mp (hl' ▸ add_pos_of_pos_of_nonneg hc (mul_nonneg hk hb.le)))
  · apply (div_lt_div_iff₀ (pos hb) (pos hc)).mpr
    exact_mod_cast (sub_pos.mp (hr' ▸ add_pos_of_pos_of_nonneg ha (mul_nonneg hk hc.le)))

private theorem wide_cohn_tree_index_order (k : ℕ) (ℓ : ℤ) (w : List Bool) :
    cohnIndex (wideGenCohnTree k ℓ w).1 < cohnIndex (wideGenCohnTree k ℓ w).2.1 ∧
      cohnIndex (wideGenCohnTree k ℓ w).2.1 < cohnIndex (wideGenCohnTree k ℓ w).2.2 :=
  cohn_index_order ((wideGenCohnTree_isGenCohnTriple k ℓ).1 w)

-- An extension of the path can only move the left endpoint up and the right endpoint down.
private theorem wide_cohn_tree_index_endpoints (k : ℕ) (ℓ : ℤ) (u v : List Bool) :
    cohnIndex (wideGenCohnTree k ℓ u).1 ≤ cohnIndex (wideGenCohnTree k ℓ (u ++ v)).1 ∧
      cohnIndex (wideGenCohnTree k ℓ (u ++ v)).2.2 ≤ cohnIndex (wideGenCohnTree k ℓ u).2.2 := by
  induction v using List.reverseRecOn with
  | nil => simp only [List.append_nil, le_refl, and_self]
  | append_singleton v d ih =>
    have ho := wide_cohn_tree_index_order k ℓ (u ++ v)
    rw [← List.append_assoc, wideGenCohnTree_append_singleton]
    generalize wideGenCohnTree k ℓ (u ++ v) = T at ih ho ⊢
    obtain ⟨P, Q, R⟩ := T
    cases d
    · rw [genCohnStep_false]
      exact ⟨ih.1, ho.2.le.trans ih.2⟩
    · rw [genCohnStep_true]
      exact ⟨ih.1.trans ho.1.le, ih.2⟩

private theorem wide_cohn_tree_index_branch (k : ℕ) (ℓ : ℤ) (u v : List Bool) :
    cohnIndex (wideGenCohnTree k ℓ (u ++ false :: v)).2.1 < cohnIndex (wideGenCohnTree k ℓ u).2.1 ∧
      cohnIndex (wideGenCohnTree k ℓ u).2.1 <
        cohnIndex (wideGenCohnTree k ℓ (u ++ true :: v)).2.1 := by
  have hl := (wide_cohn_tree_index_order k ℓ ((u ++ [false]) ++ v)).2.trans_le
    (wide_cohn_tree_index_endpoints k ℓ (u ++ [false]) v).2
  have hr := (wide_cohn_tree_index_endpoints k ℓ (u ++ [true]) v).1.trans_lt
    (wide_cohn_tree_index_order k ℓ ((u ++ [true]) ++ v)).1
  simp only [List.append_assoc, List.singleton_append, wideGenCohnTree_append_singleton] at hl hr
  generalize wideGenCohnTree k ℓ u = T at hl hr ⊢
  obtain ⟨P, Q, R⟩ := T
  rw [genCohnStep_false] at hl
  rw [genCohnStep_true] at hr
  exact ⟨hl, hr⟩

private theorem wide_cohn_tree_index_injective_aux (k : ℕ) (ℓ : ℤ) (u v w : List Bool)
    (h : cohnIndex (wideGenCohnTree k ℓ (u ++ v)).2.1 =
      cohnIndex (wideGenCohnTree k ℓ (u ++ w)).2.1) : v = w := by
  induction v generalizing u w with
  | nil =>
    cases w with
    | nil => rfl
    | cons d w =>
      rw [List.append_nil] at h
      cases d
      · exact ((wide_cohn_tree_index_branch k ℓ u w).1.ne h.symm).elim
      · exact ((wide_cohn_tree_index_branch k ℓ u w).2.ne h).elim
  | cons d v ih =>
    cases w with
    | nil =>
      rw [List.append_nil] at h
      cases d
      · exact ((wide_cohn_tree_index_branch k ℓ u v).1.ne h).elim
      · exact ((wide_cohn_tree_index_branch k ℓ u v).2.ne h.symm).elim
    | cons e w =>
      by_cases he : d = e
      · subst e
        exact congrArg (List.cons d) (ih (u ++ [d]) w (by simpa [List.append_assoc] using h))
      · cases d <;> cases e
        · exact (he rfl).elim
        · exact (((wide_cohn_tree_index_branch k ℓ u v).1.trans
            (wide_cohn_tree_index_branch k ℓ u w).2).ne h).elim
        · exact (((wide_cohn_tree_index_branch k ℓ u w).1.trans
            (wide_cohn_tree_index_branch k ℓ u v).2).ne h.symm).elim
        · exact (he rfl).elim

/-- **Distinct paths give distinct middle matrices in the wide generalized Cohn tree.** For
every natural number $k$ and every integer $\ell$, if the vertices $(P, Q, R)$ and $(P', Q', R')$
of the wide $k$-generalized Cohn tree $\mathrm{WGCT}(k, \ell)$ at paths $w$ and $w'$ (finite
sequences of left and right steps) satisfy $Q = Q'$, then $w = w'$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 3.13. -/
public theorem wideGenCohnTree_snd_injective (k : ℕ) (ℓ : ℤ) :
    Function.Injective fun w => (wideGenCohnTree k ℓ w).2.1 := by
  intro v w h
  apply wide_cohn_tree_index_injective_aux k ℓ [] v w
  exact congrArg cohnIndex h

/-- **Middle matrices of the generalized Cohn tree are distinct.** For every natural number $k$
and every integer $\ell$, vertices of the $k$-generalized Cohn tree $\mathrm{GCT}(k, \ell)$ at
different paths have different middle matrices.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 3.16. -/
theorem genCohnTree_snd_injective (k : ℕ) (ℓ : ℤ) :
    Function.Injective fun w => (genCohnTree k ℓ w).2.1 := by
  intro v w h
  have hw : (wideGenCohnTree k ℓ (false :: v)).2.1 = (wideGenCohnTree k ℓ (false :: w)).2.1 := by
    simpa only [genCohnTree_eq_wideGenCohnTree] using h
  exact (List.cons.inj (wideGenCohnTree_snd_injective k ℓ hw)).2

private theorem cohn_step_order {k : ℕ}
    {T : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ}
    (h : CohnVertex k T) :
    (genCohnStep k false T).1 0 1 < (genCohnStep k false T).2.2 0 1 ∧
      (genCohnStep k true T).2.2 0 1 < (genCohnStep k true T).1 0 1 := by
  obtain ⟨P, Q, R⟩ := T
  obtain ⟨a, b, c, ht, hab, hcb⟩ := h
  obtain ⟨_, _, _, _, hp, hq, hr, _⟩ := ht
  change P 0 1 < Q 0 1 ∧ R 0 1 < Q 0 1
  change P 0 1 = (a : ℤ) at hp
  change Q 0 1 = (b : ℤ) at hq
  change R 0 1 = (c : ℤ) at hr
  simp only [hp, hq, hr]
  exact ⟨by exact_mod_cast hab, by exact_mod_cast hcb⟩

private theorem cohn_step_injective {k : ℕ}
    {T U : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ}
    (hT : CohnVertex k T) (hU : CohnVertex k U) (dir : Bool)
    (he : genCohnStep k dir T = genCohnStep k dir U) : T = U := by
  obtain ⟨P, Q, R⟩ := T
  obtain ⟨P', Q', R'⟩ := U
  obtain ⟨_, _, _, ht, _, _⟩ := hT
  obtain ⟨_, _, _, hu, _, _⟩ := hU
  obtain ⟨hp, _, hr, ht, _, _, _, _⟩ := ht
  obtain ⟨_, _, _, hu, _, _, _, _⟩ := hu
  cases dir
  · have hP : P = P' := congrArg (fun t => t.1) he
    have hQ : Q = Q' := congrArg (fun t => t.2.2) he
    subst P'
    subst Q'
    have hm : P * R = P * R' := by
      simpa only [sub_add_cancel] using congrArg (· + genCohnS k) (ht.symm.trans hu)
    have heR := congrArg (P.adjugate * ·) hm
    simp only [← mul_assoc, Matrix.adjugate_mul, hp.1, one_smul, one_mul] at heR
    rw [heR]
  · have hQ : Q = Q' := congrArg (fun t => t.1) he
    have hR : R = R' := congrArg (fun t => t.2.2) he
    subst Q'
    subst R'
    have hm : P * R = P' * R := by
      simpa only [sub_add_cancel] using congrArg (· + genCohnS k) (ht.symm.trans hu)
    have heP := congrArg (· * R.adjugate) hm
    simp only [mul_assoc, Matrix.mul_adjugate, hr.1, one_smul, mul_one] at heP
    rw [heP]

private theorem cohn_tree_nil_order (k : ℕ) (ℓ : ℤ) :
    (genCohnTree k ℓ []).1 0 1 = (genCohnTree k ℓ []).2.2 0 1 := rfl

private theorem cohn_tree_injective {k : ℕ} {ℓ ℓ' : ℤ} {w w' : List Bool}
    (he : genCohnTree k ℓ w = genCohnTree k ℓ' w') : (ℓ, w) = (ℓ', w') := by
  induction w using List.reverseRecOn generalizing ℓ' w' with
  | nil =>
    induction w' using List.reverseRecOn with
    | nil =>
      have hl : ℓ = ℓ' := congrArg (fun t => t.1 0 0) he
      rw [hl]
    | append_singleton w' dir _ =>
      rw [cohn_tree_append] at he
      have ho := cohn_step_order (cohn_tree_vertex k ℓ' w')
      have hr := cohn_tree_nil_order k ℓ
      rw [he] at hr
      cases dir with
      | false => exact ((ne_of_lt ho.1) hr).elim
      | true => exact ((ne_of_gt ho.2) hr).elim
  | append_singleton w dir ih =>
    induction w' using List.reverseRecOn with
    | nil =>
      rw [cohn_tree_append] at he
      have ho := cohn_step_order (cohn_tree_vertex k ℓ w)
      have hr := cohn_tree_nil_order k ℓ'
      rw [← he] at hr
      cases dir with
      | false => exact ((ne_of_lt ho.1) hr).elim
      | true => exact ((ne_of_gt ho.2) hr).elim
    | append_singleton w' dir' _ =>
      rw [cohn_tree_append, cohn_tree_append] at he
      by_cases hd : dir = dir'
      · subst dir'
        have hh := cohn_step_injective (cohn_tree_vertex k ℓ w)
          (cohn_tree_vertex k ℓ' w') dir he
        have hp := ih hh
        obtain ⟨hl, hw⟩ := Prod.mk.inj hp
        rw [hl, hw]
      · cases dir with
        | false =>
          cases dir' with
          | false => exact (hd rfl).elim
          | true =>
            have ho := (cohn_step_order (cohn_tree_vertex k ℓ w)).1
            have ho' := (cohn_step_order (cohn_tree_vertex k ℓ' w')).2
            rw [he] at ho
            exact (lt_asymm ho ho').elim
        | true =>
          cases dir' with
          | true => exact (hd rfl).elim
          | false =>
            have ho := (cohn_step_order (cohn_tree_vertex k ℓ w)).2
            have ho' := (cohn_step_order (cohn_tree_vertex k ℓ' w')).1
            rw [he] at ho
            exact (lt_asymm ho ho').elim

private theorem cohn_exists {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) (hab : a < b) (hcb : c < b) :
    ∃ p : ℤ × List Bool, genCohnTree k p.1 p.2 = (P, Q, R) := by
  induction b using Nat.strong_induction_on generalizing a c P Q R with
  | ind b ih =>
    have ht := h.2.2.2.2.2.2.2
    rcases lt_trichotomy a c with hac | hac | hca
    · let d := (a ^ 2 + k * a * c + c ^ 2) / b
      obtain ⟨hp, hs⟩ := cohn_left_parent h
      have hd : d < c := markov_descent_lt ht hac hcb
      obtain ⟨⟨ℓ, w⟩, hw⟩ := ih c hcb hp hac hd
      refine ⟨(ℓ, w ++ [false]), ?_⟩
      rw [cohn_tree_append, hw, hs]
    · subst c
      obtain ⟨ha, hb⟩ := markov_equal_endpoints ht hab
      subst a
      subst b
      exact ⟨(P 0 0, []), cohn_root h⟩
    · let d := (a ^ 2 + k * a * c + c ^ 2) / b
      obtain ⟨hp, hs⟩ := cohn_right_parent h
      have heq : (c ^ 2 + k * c * a + a ^ 2) / b = d := by
        dsimp only [d]
        congr 1
        ring
      have hd : d < a := by
        simpa only [heq] using markov_descent_lt (markov_swap ht) hca hab
      obtain ⟨⟨ℓ, w⟩, hw⟩ := ih a hab hp hd hca
      refine ⟨(ℓ, w ++ [true]), ?_⟩
      rw [cohn_tree_append, hw, hs]

/-- **Cohn triples sit at a unique vertex of a Cohn tree.** Let $(P, Q, R)$ be a
$k$-generalized Cohn triple associated with $(a, b, c)$, where $b > \max\{a, c\}$. Then there is
exactly one pair $(\ell, w)$ of an integer $\ell$ and a path $w$ (a finite sequence of left and
right moves) such that $(P, Q, R)$ is the vertex of the $k$-generalized Cohn tree
$\mathrm{GCT}(k, \ell)$ reached along $w$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 3.17. -/
public theorem IsGenCohnTriple.existsUnique_mem_genCohnTree {k a b c : ℕ}
    {P Q R : Matrix (Fin 2) (Fin 2) ℤ} (h : IsGenCohnTriple k P Q R a b c) (hab : a < b)
    (hcb : c < b) : ∃! p : ℤ × List Bool, genCohnTree k p.1 p.2 = (P, Q, R)
    := by
  obtain ⟨p, hp⟩ := cohn_exists h hab hcb
  refine ⟨p, hp, ?_⟩
  rintro ⟨ℓ, w⟩ hw
  exact cohn_tree_injective (hw.trans hp.symm)

/-- **Generalized Cohn triples with largest middle entry lie in wide generalized Cohn trees.**
Let $k$ be a natural number and let $(P, Q, R)$ be a $k$-generalized Cohn triple associated with
$(a, b, c)$, where $a \le b$ and $c \le b$. Then there are an integer $\ell$ and a path $w$ such
that $(P, Q, R)$ is the vertex of the wide $k$-generalized Cohn tree $\mathrm{WGCT}(k, \ell)$
reached along $w$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 3.10. -/
public theorem IsGenCohnTriple.mem_wideGenCohnTree {k a b c : ℕ}
    {P Q R : Matrix (Fin 2) (Fin 2) ℤ} (h : IsGenCohnTriple k P Q R a b c) (hab : a ≤ b)
    (hcb : c ≤ b) : ∃ ℓ w, wideGenCohnTree k ℓ w = (P, Q, R) := by
  by_cases htie : a = b ∨ c = b
  · obtain ⟨rfl, rfl, rfl⟩ := markov_eq_one_of_tied_max h.2.2.2.2.2.2.2 hab hcb htie
    obtain ⟨ℓ, rfl, rfl, rfl⟩ := (isGenCohnTriple_one_iff k).2 P Q R h
    exact ⟨ℓ, [], wideGenCohnTree_nil k ℓ⟩
  obtain ⟨⟨ℓ, w⟩, hw, _⟩ := h.existsUnique_mem_genCohnTree
    (lt_of_le_of_ne hab (fun ha ↦ htie (Or.inl ha)))
    (lt_of_le_of_ne hcb (fun hc ↦ htie (Or.inr hc)))
  exact ⟨ℓ, false :: w, (genCohnTree_eq_wideGenCohnTree k ℓ w).symm.trans hw⟩

private theorem cohn_lift_classical {a b c : ℕ} (h : IsGenMarkovTriple 0 a b c)
    (hab : a ≤ b) (hcb : c ≤ b) :
    ∃ w, IsGenCohnTriple 0 (wideGenCohnTree 0 0 w).1 (wideGenCohnTree 0 0 w).2.1
      (wideGenCohnTree 0 0 w).2.2 a b c := by
  induction b using Nat.strong_induction_on generalizing a c with
  | ind b ih =>
    by_cases htie : a = b ∨ c = b
    · obtain ⟨rfl, rfl, rfl⟩ := markov_eq_one_of_tied_max h hab hcb htie
      exact ⟨[], cohn_wide_root 0 0⟩
    have hab' : a < b := lt_of_le_of_ne hab (fun ha ↦ htie (Or.inl ha))
    have hcb' : c < b := lt_of_le_of_ne hcb (fun hc ↦ htie (Or.inr hc))
    by_cases he : a = c
    · subst c
      obtain ⟨rfl, rfl⟩ := markov_equal_endpoints h hab'
      exact ⟨[false], (cohn_wide_root 0 0).step.1⟩
    -- Descend through the larger endpoint and lift the inverse jump from its Cohn triple.
    let d := (a ^ 2 + 0 * a * c + c ^ 2) / b
    obtain ⟨hjump, hmul, _⟩ := markov_jump h
    have hpos : 0 < a ∨ 0 < c := by omega
    have hnum : 0 < a ^ 2 + 0 * a * c + c ^ 2 := by
      rcases hpos with ha' | hc' <;> positivity
    have hd : 0 < d := Nat.pos_of_mul_pos_right (b := b) (hmul ▸ hnum)
    have hback : (a ^ 2 + 0 * a * c + c ^ 2) / d = b := by
      rw [← hmul, Nat.mul_div_cancel_left _ hd]
    dsimp only [d] at hback
    by_cases hac : a < c
    · obtain ⟨w, hw⟩ := ih c hcb' (markov_swap (markov_rotate hjump)) hac.le
        (markov_descent_lt h hac hcb').le
      refine ⟨w ++ [false], ?_⟩
      rw [wideGenCohnTree_append_singleton]
      simpa only [genCohnStep, hback] using hw.step.1
    · have hca : c < a := by omega
      have hdiv : (c ^ 2 + 0 * c * a + a ^ 2) / b = d := by
        dsimp only [d]
        congr 1
        ring
      have hda : d < a := by
        simpa only [hdiv] using markov_descent_lt (markov_swap h) hca hab'
      obtain ⟨w, hw⟩ := ih a hab' (markov_rotate (markov_swap hjump)) hda.le hca.le
      refine ⟨w ++ [true], ?_⟩
      rw [wideGenCohnTree_append_singleton]
      simpa only [genCohnStep, hback] using hw.step.2

/- Access the upper-right entries without unfolding `IsGenCohnTriple`. -/
public theorem IsGenCohnTriple.upper_right_entries {k a b c : ℕ}
    {P Q R : Matrix (Fin 2) (Fin 2) ℤ} (h : IsGenCohnTriple k P Q R a b c) :
    P 0 1 = a ∧ Q 0 1 = b ∧ R 0 1 = c := by
  obtain ⟨_, _, _, _, hp, hq, hr, _⟩ := h
  exact ⟨hp, hq, hr⟩

/-- **Cohn steps reach every classical Markov triple whose middle entry is largest.** A Cohn
triple is a $0$-generalized Cohn triple, so the matrix $S$ is zero and $Q=PR$. The left step is
$(P,Q,R) \mapsto (P,PQ,Q)$ and the right step is $(P,Q,R) \mapsto (Q,QR,R)$. For every Markov
triple $(a,b,c)$ with $a \le b$ and $c \le b$, there is a Cohn triple $(P_0,Q_0,R_0)$ associated
with $(1,1,1)$ and a finite sequence of left and right steps taking it to a Cohn triple
associated with $(a,b,c)$. For any Cohn triple $(P,Q,R)$ associated with $(a,b,c)$, the
$(1,2)$-entries of the left step are $(a,\lfloor (a^2+b^2)/c \rfloor,b)$, and the $(1,2)$-entries
of the right step are $(b,\lfloor (b^2+c^2)/a \rfloor,c)$: the two steps induce the left and
right Vieta jumpings of $(a,b,c)$.

Source: Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.9 (citing Martin Aigner,
Theorem 4.7). -/
public theorem cohnTriple_reachable :
    (∀ a b c, IsGenMarkovTriple 0 a b c → a ≤ b → c ≤ b →
      ∃ P₀ Q₀ R₀ w, IsGenCohnTriple 0 P₀ Q₀ R₀ 1 1 1 ∧
        (let T := genCohnPath 0 (P₀, Q₀, R₀) w
         IsGenCohnTriple 0 T.1 T.2.1 T.2.2 a b c)) ∧
    ∀ P Q R a b c d, IsGenCohnTriple 0 P Q R a b c →
      (genCohnStep 0 d (P, Q, R)).1 0 1 = (genMarkovVieta 0 d (a, b, c)).1 ∧
        (genCohnStep 0 d (P, Q, R)).2.1 0 1 = (genMarkovVieta 0 d (a, b, c)).2.1 ∧
        (genCohnStep 0 d (P, Q, R)).2.2 0 1 = (genMarkovVieta 0 d (a, b, c)).2.2 := by
  constructor
  · intro a b c h hab hcb
    obtain ⟨w, hw⟩ := cohn_lift_classical h hab hcb
    exact ⟨genCohnP1 0 0, genCohnQ1 0 0, genCohnR1 0 0, w, cohn_wide_root 0 0, hw⟩
  · intro P Q R a b c d h
    cases d
    · rw [genMarkovVieta_false]
      exact h.step.1.upper_right_entries
    · rw [genMarkovVieta_true]
      exact h.step.2.upper_right_entries

-- The left subtree at parameter zero has root endpoint indices 0 and 1. Descendants
-- stay between those endpoints, and their middle indices stay strictly inside.
private theorem classical_cohn_index_bounds (w : List Bool) :
    0 < cohnIndex (wideGenCohnTree 0 0 (false :: w)).2.1 ∧
      cohnIndex (wideGenCohnTree 0 0 (false :: w)).2.1 < 1 := by
  have hbase : cohnIndex (wideGenCohnTree 0 0 [false]).1 = 0 ∧
      cohnIndex (wideGenCohnTree 0 0 [false]).2.2 = 1 := by
    rw [show [false] = [] ++ [false] by rfl, wideGenCohnTree_append_singleton,
      wideGenCohnTree_nil, genCohnStep_false]
    norm_num [cohnIndex, genCohnP1, genCohnQ1]
  have hends := wide_cohn_tree_index_endpoints 0 0 [false] w
  rw [hbase.1, hbase.2] at hends
  have hmid := wide_cohn_tree_index_order 0 0 (false :: w)
  exact ⟨hends.1.trans_lt hmid.1, hmid.2.trans_le hends.2⟩

-- For the positive congruence, the upper-left entry of the Cohn middle matrix is the
-- unique residue in (0, b); its upper-right entry is b.
private theorem exists_cohn_with_residue {a b c x : ℕ} (hb : 1 < b)
    (h : IsGenMarkovTriple 0 a b c) (hab : a ≤ b) (hcb : c ≤ b) (hx : 0 < x ∧ x < b)
    (hu : (b : ℤ) ∣ a * x - c) :
    ∃ w, let T := wideGenCohnTree 0 0 (false :: w)
         IsGenCohnTriple 0 T.1 T.2.1 T.2.2 a b c ∧ T.2.1 0 0 = x := by
  have hne : ¬ (a = b ∨ c = b) := fun ht =>
    hb.ne' (markov_eq_one_of_tied_max h hab hcb ht).2.1
  obtain ⟨w, hw, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once 0).2 a b c h
    (lt_of_le_of_ne hab fun he => hne (Or.inl he)) (lt_of_le_of_ne hcb fun he => hne (Or.inr he))
  have hw' := (wideGenMarkovTree_cons 0 false w).trans hw
  have hT := (wideGenCohnTree_isGenCohnTriple 0 0).1 (false :: w)
  rw [hw'] at hT
  generalize hM : wideGenCohnTree 0 0 (false :: w) = T at hT
  obtain ⟨P, Q, R⟩ := T
  refine ⟨w, ?_⟩
  dsimp only
  rw [hM]
  refine ⟨hT, ?_⟩
  obtain ⟨hp, hq, hr⟩ := hT.upper_right_entries
  have hcross := (cohn_index_cross_sub hT).1
  rw [hp, hq, hr] at hcross
  simp only [Nat.cast_zero, zero_mul, add_zero] at hcross
  have hmod : (b : ℤ) ∣ (a : ℤ) * (Q 0 0 - x) := by
    obtain ⟨z, hz⟩ := hu
    exact ⟨P 0 0 - z, by linear_combination hcross - hz⟩
  have hcancel := h.pairwise_coprime.1.symm.isCoprime.dvd_of_dvd_mul_left hmod
  have hresidue := Int.modEq_iff_dvd.mpr hcancel
  change Q 0 1 = (b : ℤ) at hq
  have hbounds := classical_cohn_index_bounds w
  rw [hM] at hbounds
  simp only [cohnIndex, hq, Int.cast_natCast] at hbounds
  have hbq : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have hlo : 0 < Q 0 0 := by
    have hh := (lt_div_iff₀ hbq).mp hbounds.1
    exact_mod_cast (show (0 : ℚ) < (Q 0 0 : ℚ) by simpa using hh)
  have hhi : Q 0 0 < (b : ℤ) := by
    have hh := (div_lt_iff₀ hbq).mp hbounds.2
    exact_mod_cast (show (Q 0 0 : ℚ) < b by simpa using hh)
  have hx₀ : 0 ≤ (x : ℤ) := by positivity
  have hx₁ : (x : ℤ) < b := by exact_mod_cast hx.2
  rw [Int.ModEq, Int.emod_eq_of_lt hx₀ hx₁, Int.emod_eq_of_lt hlo.le hhi] at hresidue
  exact hresidue.symm

private theorem cohn_matrix_eq_of_entries {b x : ℕ} (hb : 0 < b)
    {Q Q' : Matrix (Fin 2) (Fin 2) ℤ} (hQ : IsGenCohnMatrix 0 Q) (hQ' : IsGenCohnMatrix 0 Q')
    (hq : Q 0 1 = b) (hq' : Q' 0 1 = b) (hx : Q 0 0 = x) (hx' : Q' 0 0 = x) : Q = Q' := by
  have e₀₀ := hx.trans hx'.symm
  have e₀₁ := hq.trans hq'.symm
  have e₁₁ : Q 1 1 = Q' 1 1 := by
    have ht := (cohn_trace hQ hq).trans (cohn_trace hQ' hq').symm
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, e₀₀] at ht
    omega
  have e₁₀ : Q 1 0 = Q' 1 0 := by
    have hd := hQ.det_eq_one.trans hQ'.det_eq_one.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two, e₀₀, e₁₁, hq, hq'] at hd
    apply (Int.mul_eq_mul_left_iff (c := (b : ℤ)) (by positivity)).mp
    omega
  ext i j
  fin_cases i <;> fin_cases j
  · exact e₀₀
  · exact e₀₁
  · exact e₁₀
  · exact e₁₁

private theorem eq_of_common_positive_residue {a c a' c' b x : ℕ} (hb : 1 < b)
    (h : IsGenMarkovTriple 0 a b c) (h' : IsGenMarkovTriple 0 a' b c')
    (hmax : a ≤ b ∧ c ≤ b) (hmax' : a' ≤ b ∧ c' ≤ b) (hx : 0 < x ∧ x < b)
    (hu : (b : ℤ) ∣ a * x - c) (hu' : (b : ℤ) ∣ a' * x - c') : a = a' ∧ c = c' := by
  obtain ⟨w, hw, hxw⟩ := exists_cohn_with_residue hb h hmax.1 hmax.2 hx hu
  obtain ⟨w', hw', hxw'⟩ := exists_cohn_with_residue hb h' hmax'.1 hmax'.2 hx hu'
  obtain ⟨hp, hq, hr⟩ := hw.upper_right_entries
  obtain ⟨hp', hq', hr'⟩ := hw'.upper_right_entries
  have he := cohn_matrix_eq_of_entries (by omega) hw.2.1 hw'.2.1 hq hq' hxw hxw'
  have hpaths := List.cons.inj (wideGenCohnTree_snd_injective 0 0 he)
  rw [hpaths.2] at hp hr
  exact ⟨by exact_mod_cast hp.symm.trans hp', by exact_mod_cast hr.symm.trans hr'⟩

-- Reversing the endpoints turns the negative congruence into the positive one: modulo
-- b, the Markov equation gives c² = -a², and a is coprime to b.
private theorem dvd_mul_sub_of_dvd_mul_add {a b c x : ℕ} (h : IsGenMarkovTriple 0 a b c)
    (hu : (b : ℤ) ∣ a * x + c) : (b : ℤ) ∣ c * x - a := by
  have he := (isGenMarkovTriple_iff.mp h).2.2.2
  simp only [zero_mul, add_zero, mul_zero] at he
  have he' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by
    exact_mod_cast he
  obtain ⟨z, hz⟩ := hu
  apply h.pairwise_coprime.1.symm.isCoprime.dvd_of_dvd_mul_left
  refine ⟨(c : ℤ) * z - (3 * a * c - b), ?_⟩
  linear_combination (c : ℤ) * hz - he'

/-- **Markov triples with a common characteristic number agree up to order.** Let $m \ge 5$
and let $(m, m_2, m_3)$ and $(m, n_2, n_3)$ be Markov triples (that is, $0$-generalized Markov
triples) with $m_2, m_3, n_2, n_3 \le m$. Suppose some integer $x$ with $0 < x < m$ satisfies
$m_2 x \equiv \pm m_3 \pmod{m}$ and $n_2 x \equiv \pm n_3 \pmod{m}$, where the two signs are
chosen independently. Then $(m_2, m_3) = (n_2, n_3)$ or $(m_2, m_3) = (n_3, n_2)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 1.11 (citing Aigner,
Proposition 3.15). -/
public theorem markov_eq_of_characteristic_number_eq {m m₂ m₃ n₂ n₃ x : ℕ}
    (hm : 5 ≤ m) (h₁ : IsGenMarkovTriple 0 m m₂ m₃) (h₂ : IsGenMarkovTriple 0 m n₂ n₃)
    (hm₁ : m₂ ≤ m ∧ m₃ ≤ m) (hm₂ : n₂ ≤ m ∧ n₃ ≤ m) (hx : 0 < x ∧ x < m)
    (hu₁ : (m : ℤ) ∣ m₂ * x - m₃ ∨ (m : ℤ) ∣ m₂ * x + m₃)
    (hu₂ : (m : ℤ) ∣ n₂ * x - n₃ ∨ (m : ℤ) ∣ n₂ * x + n₃) :
    (m₂ = n₂ ∧ m₃ = n₃) ∨ (m₂ = n₃ ∧ m₃ = n₂) := by
  have h₁' := markov_rotate (markov_rotate h₁)
  have h₂' := markov_rotate (markov_rotate h₂)
  have hb : 1 < m := by omega
  rcases hu₁ with hpos₁ | hneg₁ <;> rcases hu₂ with hpos₂ | hneg₂
  · exact Or.inl (eq_of_common_positive_residue hb (markov_swap h₁') (markov_swap h₂')
      hm₁ hm₂ hx hpos₁ hpos₂)
  · exact Or.inr (eq_of_common_positive_residue hb (markov_swap h₁') h₂' hm₁ hm₂.symm hx
      hpos₁ (dvd_mul_sub_of_dvd_mul_add (markov_swap h₂') hneg₂))
  · exact Or.inr (eq_of_common_positive_residue hb (markov_swap h₂') h₁' hm₂ hm₁.symm hx
      hpos₂ (dvd_mul_sub_of_dvd_mul_add (markov_swap h₁') hneg₁) |>.symm.imp Eq.symm Eq.symm)
  · exact Or.inl (eq_of_common_positive_residue hb h₁' h₂' hm₁.symm hm₂.symm hx
      (dvd_mul_sub_of_dvd_mul_add (markov_swap h₁') hneg₁)
      (dvd_mul_sub_of_dvd_mul_add (markov_swap h₂') hneg₂) |>.symm)

end

end MetaMathlibExt
