/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.ControlTheory.Realization.TransferMatrixFractions
public import MathlibExt.ControlTheory.TimeVarying.Discrete
public import MathlibExt.LinearAlgebra.LinearRecurrence.CompanionDynamics

/-!
# Wanted: controller-form realization of a proper rational transfer matrix

Two wanted theorems over `ℝ` or `ℂ` (modelled by `RCLike`):

* `ControlTheory.ControllerForm.block_realization` is about the block controller form
  `(A, B, C, D)` of `G = D + N / d`, for a monic common denominator `d` of degree `r` and a
  polynomial matrix `N` whose entries have degree less than `r`. Its state matrix is the companion
  matrix of `d` (`MetaMathlibExt.LinearRecurrence.companionMatrix`) Kronecker-multiplied with the
  identity, and `C` lists the coefficient matrices of `N`. For `r ≥ 1` it states the
  characteristic polynomial, the invertibility of `sI - A`, the transfer identity (with
  `ControlTheory.RatMatrix.rationalTransferMatrix`) and controllability; the degenerate case
  `r = 0` is stated separately.
* `ControlTheory.ControllerForm.siso_realization` is about the scalar case `π / q`, with the
  companion matrix of `q`, for `n ≥ 1` and for `n = 0`.

Controllability is the steering property of `ControlTheory.tvTraj`, as in
`MathlibExt.Analysis.Control.discrete_reachability_and_null_controllability`. Values at a complex
point `s` apply the canonical embedding `RCLike.map K ℂ` to matrix entries and to polynomial
coefficients; a polynomial `f` is then evaluated as `f.sum fun i x => RCLike.map K ℂ x * s ^ i`.

## References

* [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
  (author's PDF of the 2nd edition: Definition 5.1.5, p. 184; Lemma/Exercise 5.1.6, p. 185;
  Proposition 6.7.1, p. 298; Remark 6.7.4, p. 299)][sontag1998mathematical]
-/

set_option autoImplicit false

open Matrix
open scoped Polynomial Kronecker

namespace ControlTheory.ControllerForm

/-- **Controller-form realization of a proper rational transfer matrix.** Let $\mathbb{K}$ be
$\mathbb{R}$ or $\mathbb{C}$, and let $p$, $m$ and $r$ be natural numbers. Let $D$ be a
$p \times m$ matrix over $\mathbb{K}$. Let $d$ be a monic polynomial over $\mathbb{K}$ of degree
$r$, written $d(s) = s^r + d_{r-1} s^{r-1} + \dots + d_1 s + d_0$. Let $N$ be a $p \times m$
matrix of polynomials over $\mathbb{K}$, each of degree less than $r$ (zero entries allowed),
written $N(s) = N_0 + N_1 s + \dots + N_{r-1} s^{r-1}$ with
$N_0, \dots, N_{r-1} \in \mathbb{K}^{p \times m}$. Let $G$ be the $p \times m$ matrix of rational
functions over $\mathbb{K}$ with entries $G_{kl} = D_{kl} + N_{kl}/d$.

Index the $rm$ state coordinates by the pairs $(j, a)$ with $0 \le j < r$ and $0 \le a < m$, in
$r$ consecutive blocks of $m$ coordinates, and write $I_m$ for the $m \times m$ identity matrix.
Let $A$ be the $rm \times rm$ matrix whose $(j, j')$ block is $I_m$ if $j < r - 1$ and
$j' = j + 1$, is $-d_{j'} I_m$ if $j = r - 1$, and is zero otherwise. Let $B$ be the
$rm \times m$ matrix whose last block is $I_m$ and whose other blocks are zero, and let
$C = [N_0 \; N_1 \; \cdots \; N_{r-1}]$, a $p \times rm$ matrix. Write $I$ for the
$rm \times rm$ identity matrix, $\operatorname{adj}$ for the adjugate matrix, and
$C(sI - A)^{-1}B + D$ for the $p \times m$ matrix of rational functions in the indeterminate $s$
whose $(k, l)$ entry is
$\bigl((C \operatorname{adj}(sI - A) B)_{kl} + D_{kl} \det(sI - A)\bigr) / \det(sI - A)$. Let
$\varphi$ be the embedding of $\mathbb{K}$ into $\mathbb{C}$ given by
$\varphi(\xi) = \operatorname{Re} \xi + \operatorname{Im} \xi \cdot \mathrm{i}$, where
$\operatorname{Re}$ and $\operatorname{Im}$ are the real and imaginary parts and $\mathrm{i}$ is
the imaginary unit (the inclusion if $\mathbb{K} = \mathbb{R}$, the identity if
$\mathbb{K} = \mathbb{C}$). For a matrix $M$ over $\mathbb{K}$ write $M^\varphi$ for the complex
matrix with entries $\varphi(M_{kl})$, and for a polynomial $f = \sum_k f_k s^k$ over
$\mathbb{K}$ and a complex number $s$ write $f^\varphi(s) = \sum_k \varphi(f_k) s^k$.

If $r \ge 1$, then:

1. $\det(sI - A) = d(s)^m$ as polynomials in $s$. If $m \ge 1$, then for every
   $s \in \mathbb{C}$ the complex matrix $sI - A^\varphi$ is invertible if and only if
   $d^\varphi(s) \ne 0$. If $m = 0$, then there are no state coordinates and, for every
   $s \in \mathbb{C}$, the matrix $sI - A^\varphi$ is invertible, its determinant is $1$, and
   $d^\varphi(s)^m = 1$.
2. $C(sI - A)^{-1}B + D = G$. For every $s \in \mathbb{C}$ with $d^\varphi(s) \ne 0$, the complex
   matrix $C^\varphi (sI - A^\varphi)^{-1} B^\varphi + D^\varphi$, with $(sI - A^\varphi)^{-1}$
   the inverse matrix, has $(k, l)$ entry $\varphi(D_{kl}) + N_{kl}^\varphi(s) / d^\varphi(s)$.
3. The pair $(A, B)$ is controllable: for all $v, w \in \mathbb{K}^{rm}$ there are a number of
   steps $T \ge 0$ and inputs $u_0, u_1, \ldots \in \mathbb{K}^m$ such that the solution of
   $x_{t+1} = A x_t + B u_t$ with $x_0 = v$ satisfies $x_T = w$.

If $r = 0$, then $d = 1$, $N = 0$ and $G = D$ (the entries of $G$ are the constants $D_{kl}$),
there are no state coordinates, $C(sI - A)^{-1}B + D = G$, and $Cx + Du = Du$ for every state $x$
and every input $u \in \mathbb{K}^m$.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(author's PDF of the 2nd edition: Definition 5.1.5, p. 184; Lemma/Exercise 5.1.6, p. 185;
Proposition 6.7.1, p. 298; Remark 6.7.4, p. 299)][sontag1998mathematical]. For $m = 1$ the pair
$(A, B)$ is the pair of Definition 5.1.5 built from the coefficients of $d$, which Lemma/Exercise
5.1.6 states is controllable, with $\det(sI - A) = d(s)$. Proposition 6.7.1 and Remark 6.7.4
relate realizations to rational matrices through the series of $C(sI - A)^{-1}B$ in powers of
$s^{-1}$. The source does not prove the clauses on the determinant and on controllability for
$m \ne 1$, the invertibility criterion, the two transfer identities, or the clauses for $r = 0$.
-/
public theorem_wanted block_realization {K : Type*} [RCLike K] {p m r : ℕ}
    (D : Matrix (Fin p) (Fin m) K) (d : K[X]) (hd : d.Monic) (hdr : d.natDegree = r)
    (N : Matrix (Fin p) (Fin m) K[X]) (hN : ∀ a b, (N a b).degree < r)
    (G : Matrix (Fin p) (Fin m) (RatFunc K))
    (hG : ∀ a b, G a b = algebraMap K (RatFunc K) (D a b) +
      algebraMap K[X] (RatFunc K) (N a b) / algebraMap K[X] (RatFunc K) d) :
    let A : Matrix (Fin r × Fin m) (Fin r × Fin m) K :=
      MetaMathlibExt.LinearRecurrence.companionMatrix ⟨r, fun i => -d.coeff i⟩ ⊗ₖ 1
    let B : Matrix (Fin r × Fin m) (Fin m) K :=
      Matrix.of fun i b => if (i.1 : ℕ) + 1 = r ∧ i.2 = b then 1 else 0
    let C : Matrix (Fin p) (Fin r × Fin m) K := Matrix.of fun c j => (N c j.2).coeff j.1
    let φ : K → ℂ := RCLike.map K ℂ
    let ev : K[X] → ℂ → ℂ := fun f s => f.sum fun i x => φ x * s ^ i
    (1 ≤ r →
      (A.charpoly = d ^ m ∧
        (1 ≤ m → ∀ s : ℂ, IsUnit (scalar (Fin r × Fin m) s - A.map φ) ↔ ev d s ≠ 0) ∧
        (m = 0 → Fintype.card (Fin r × Fin m) = 0 ∧ ∀ s : ℂ,
          IsUnit (scalar (Fin r × Fin m) s - A.map φ) ∧
            (scalar (Fin r × Fin m) s - A.map φ).det = 1 ∧ ev d s ^ m = 1)) ∧
      (ControlTheory.RatMatrix.rationalTransferMatrix A B C D = G ∧
        ∀ s : ℂ, ev d s ≠ 0 →
          C.map φ * (scalar (Fin r × Fin m) s - A.map φ)⁻¹ * B.map φ + D.map φ =
            Matrix.of fun a b => φ (D a b) + ev (N a b) s / ev d s) ∧
      ∀ v w : Fin r × Fin m → K, ∃ (T : ℕ) (u : ℕ → Fin m → K),
        ControlTheory.tvTraj (fun _ => A) (fun _ => B) u v T = w) ∧
    (r = 0 →
      d = 1 ∧ N = 0 ∧ G = D.map (algebraMap K (RatFunc K)) ∧
        Fintype.card (Fin r × Fin m) = 0 ∧
        ControlTheory.RatMatrix.rationalTransferMatrix A B C D = G ∧
        ∀ (x : Fin r × Fin m → K) (u : Fin m → K), C *ᵥ x + D *ᵥ u = D *ᵥ u)

/-- **Controller form of a scalar proper rational function.** Let $\mathbb{K}$ be $\mathbb{R}$ or
$\mathbb{C}$ and let $n$ be a natural number. Let $q$ be a monic polynomial over $\mathbb{K}$ of
degree $n$, written $q(s) = s^n + q_{n-1} s^{n-1} + \dots + q_1 s + q_0$, and let $\pi$ be a
polynomial over $\mathbb{K}$ of degree at most $n$ (the zero polynomial allowed). Let $\delta$ be
the coefficient of $s^n$ in $\pi$, let $\rho = \pi - \delta q$, and let
$\rho_0, \dots, \rho_{n-1}$ be the coefficients of $1, s, \dots, s^{n-1}$ in $\rho$.

Number rows and columns from $0$ to $n - 1$. Let $A$ be the companion matrix of $q$: the
$n \times n$ matrix with $(j, j + 1)$ entry $1$ for $j < n - 1$, last row
$(-q_0, \dots, -q_{n-1})$, and all other entries $0$. Let $b$ be the $n \times 1$ column with
last entry $1$ and all other entries $0$, and let $c = (\rho_0, \dots, \rho_{n-1})$, a
$1 \times n$ row; for $n = 0$ the matrices $A$, $b$ and $c$ have no entries. Write $I$ for the
$n \times n$ identity matrix, $\operatorname{adj}$ for the adjugate matrix, and
$c(sI - A)^{-1}b + \delta$ for the $1 \times 1$ matrix whose entry is the rational function
$\bigl(c \operatorname{adj}(sI - A) b + \delta \det(sI - A)\bigr) / \det(sI - A)$ in the
indeterminate $s$. Let $\varphi$ be the embedding of $\mathbb{K}$ into $\mathbb{C}$ given by
$\varphi(\xi) = \operatorname{Re} \xi + \operatorname{Im} \xi \cdot \mathrm{i}$, where
$\operatorname{Re}$ and $\operatorname{Im}$ are the real and imaginary parts and $\mathrm{i}$ is
the imaginary unit (the inclusion if $\mathbb{K} = \mathbb{R}$, the identity if
$\mathbb{K} = \mathbb{C}$). For a matrix $M$ over $\mathbb{K}$ write $M^\varphi$ for the complex
matrix with entries $\varphi(M_{kl})$, and for a polynomial $f = \sum_k f_k s^k$ over
$\mathbb{K}$ and a complex number $s$ write $f^\varphi(s) = \sum_k \varphi(f_k) s^k$.

If $n \ge 1$, then $\rho$ has degree less than $n$, $c(sI - A)^{-1}b + \delta$ is the
$1 \times 1$ matrix with entry $\pi / q$, and for every $s \in \mathbb{C}$ with
$q^\varphi(s) \ne 0$ the $1 \times 1$ complex matrix
$c^\varphi (sI - A^\varphi)^{-1} b^\varphi + \varphi(\delta)$, with $(sI - A^\varphi)^{-1}$ the
inverse matrix, has entry $\pi^\varphi(s) / q^\varphi(s)$.

If $n = 0$, then $q = 1$, $\pi$ is the constant polynomial $\delta$, and
$c(sI - A)^{-1}b + \delta$ is the $1 \times 1$ matrix with entry $\pi / q$.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(author's PDF of the 2nd edition: Definition 5.1.5, p. 184)][sontag1998mathematical]. For
$n \ge 1$ the pair $(A, b)$ is the pair of Definition 5.1.5 built from the coefficients of $q$.
The source does not prove the degree bound, the two transfer identities, or the clauses for
$n = 0$. -/
public theorem_wanted siso_realization {K : Type*} [RCLike K] {n : ℕ} (q : K[X]) (hq : q.Monic)
    (hqn : q.natDegree = n) (π : K[X]) (hπ : π.natDegree ≤ n) :
    let δ := π.coeff n
    let ρ := π - Polynomial.C δ * q
    let A : Matrix (Fin n) (Fin n) K :=
      MetaMathlibExt.LinearRecurrence.companionMatrix ⟨n, fun i => -q.coeff i⟩
    let b : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ => if (i : ℕ) + 1 = n then 1 else 0
    let c : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j => ρ.coeff j
    let φ : K → ℂ := RCLike.map K ℂ
    let ev : K[X] → ℂ → ℂ := fun f s => f.sum fun i x => φ x * s ^ i
    (1 ≤ n →
      ρ.degree < n ∧
        ControlTheory.RatMatrix.rationalTransferMatrix A b c (Matrix.of fun _ _ => δ) =
          Matrix.of (fun _ _ => algebraMap K[X] (RatFunc K) π / algebraMap K[X] (RatFunc K) q) ∧
        ∀ s : ℂ, ev q s ≠ 0 →
          c.map φ * (scalar (Fin n) s - A.map φ)⁻¹ * b.map φ + Matrix.of (fun _ _ => φ δ) =
            Matrix.of fun _ _ => ev π s / ev q s) ∧
    (n = 0 →
      q = 1 ∧ π = Polynomial.C δ ∧
        ControlTheory.RatMatrix.rationalTransferMatrix A b c (Matrix.of fun _ _ => δ) =
          Matrix.of (fun _ _ => algebraMap K[X] (RatFunc K) π / algebraMap K[X] (RatFunc K) q))

end ControlTheory.ControllerForm
