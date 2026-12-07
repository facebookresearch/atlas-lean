/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
public import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# Quasi-stationary copy-number law under chromosome missegregation

Follow one chromosome type along a random lineage of a clonally expanding population in which
every viable cell divides each generation. At a division each copy missegregates independently
with probability `p`, and, to first order in `p`, a cell with `c` copies gives a random daughter
`c - 1`, `c` or `c + 1` copies with probabilities `c p / 2`, `1 - c p` and `c p / 2`. Cells with
`0` or more than `N` copies are dead, an absorbing state. On the viable states `c ∈ {1, …, N}` the
transition matrix is `M = I + p J`, where `J` is tridiagonal with `J_{cc} = -c` and
`J_{c,c±1} = c / 2`.

The copy-number law among viable cells converges, for `0 < p < 1 / N` and from every founder, to
the quasi-stationary law `v = u / ∑ u` with `u_c = 2^(c-1) / c! · P_(c-1)(α)`. Here `P_0 = 1`,
`P_1 = X + 1`, `P_n = (X + n) P_(n-1) - n (n - 1) / 4 · P_(n-2)`, the polynomial `P_N` is the
characteristic polynomial `det (X I - J)`, and `α` is its largest real root. The law does not
depend on `p` or on the founder; `1 + p α` is the largest eigenvalue of `M`, and the expected
number of viable cells grows by the factor `2 (1 + p α)` per generation, or `2 (1 + p α) ^ 23`
when 23 chromosome types missegregate independently.

## Conventions

Lean indices are zero-based: the state `k : Fin N` is a cell with `k + 1` copies, so a statement
about `generator N k l` is about `J_{k+1, l+1}`. The missegregation rate `p` is any real number in
the definitions, and the theorems that need a probability model assume `0 < p` and `p < 1 / N`.
The largest root enters as a hypothesis `IsGreatest {x | (poly N).eval x = 0} α`, which forces
`N ≥ 1`; `exists_isGreatest_root` shows that such an `α` exists for every `N ≥ 1`.

## Main definitions

* `generator N`: the tridiagonal matrix `J`.
* `transition N p`: the viable transition matrix `M = I + p J`.
* `poly n`: the three-term polynomial sequence `P_n`.
* `weight N α`, `quasiStationary N α`: the vector `u` and the normalized law `v = u / ∑ u`.
* `viableLaw N p i g`: the copy-number law among viable cells after `g` generations.
* `viableCount`, `viableCountProd`: expected numbers of viable cells for one and for several
  independent chromosome types.

## Main results

* `transition_pos_iff`, `sum_transition_row`: the entries of `M` and its row sums.
* `charpoly_generator`: `det (X I - J) = P_N`; `poly_eight`: the polynomial `P_8`.
* `weight_vecMul_generator`, `weight_vecMul_transition`: for every root `α` of `P_N`, `u` is a
  left eigenvector of `J` for `α` and of `M` for `1 + p α`, for every `p`.
* `exists_isGreatest_root`, `weight_pos`: the largest real root exists, and there `u > 0`.
* `isPrimitive_transition`: `M` is primitive for `0 < p < 1 / N`.
* `tendsto_viableLaw`: convergence to the quasi-stationary law.
* `norm_le_of_det_transition_eq_zero`, `re_le_of_det_generator_eq_zero`: `1 + p α` and `α` are
  the largest eigenvalues of `M` and `J`.
* `tendsto_viableCount_ratio`, `tendsto_viableCountProd_ratio`: the growth rates.
* `quasiStationary_lt`: the law decreases strictly in the copy number, so its mode is `1`.
* `quasiStationary_copyNumber_law`: all of these together.

The model is the first-order transition matrix itself; its derivation from the binomial
missegregation of the copies (dropping terms of order `p^2`) is not formalized. The convergence
proof uses the Perron–Frobenius theorem for irreducible nonnegative matrices and the convergence
theorem for primitive stochastic matrices, applied to the Doob transform of `M` by its positive
right eigenvector.

## References

* S. Elizalde, A. M. Laughney and S. F. Bakhoum, *A Markov chain for numerical chromosomal
  instability in clonally expanding populations*, PLoS Computational Biology 14 (2018), e1006447,
  Methods, "The basic model", and Results, "Mathematical analysis of the basic model" (Lemma 1,
  Theorem 2, Lemma 3, Eqs. (2) and (3), Theorem 4) and "Limiting distributions in the basic
  model". <https://doi.org/10.1371/journal.pcbi.1006447>, PMCID PMC6150543.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.ChromosomeMissegregation

open Matrix Polynomial Filter Topology

/-- **Missegregation generator.** The $N \times N$ real matrix $J$ indexed by the copy numbers
$c, d \in \{1, \dots, N\}$, with $J_{cc} = -c$, $J_{cd} = c/2$ when $|c - d| = 1$, and
$J_{cd} = 0$ when $|c - d| \ge 2$. The index `k : Fin N` stands for the copy number $k + 1$, so
`generator N k l` is $J_{k+1, l+1}$. The matrix is tridiagonal but not symmetric:
$J_{c,c+1} = c/2$ while $J_{c+1,c} = (c+1)/2$. For $N = 0$ it is the empty matrix.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, "Mathematical analysis of the basic model", Eq. (2),
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
noncomputable def generator (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if (i : ℕ) = j then -((i : ℝ) + 1)
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then ((i : ℝ) + 1) / 2 else 0

/-- **Viable transition matrix.** For a real number $p$, the matrix $M = I + pJ$ on the copy numbers
$\{1, \dots, N\}$: $M_{cc} = 1 - cp$, $M_{cd} = cp/2$ when $|c - d| = 1$, and $M_{cd} = 0$ when
$|c - d| \ge 2$. In the model, each of the $c$ copies in a dividing cell missegregates
independently with probability $p$; to first order in $p$ a random daughter receives $c - 1$, $c$
or $c + 1$ copies with probabilities $cp/2$, $1 - cp$ and $cp/2$, and daughters with $0$ or
$N + 1$ copies are dead. So $M$ is the transition matrix restricted to the viable states, and
$(M^g)_{cd}$ is the fraction, among the $2^g$ potential descendants after $g$ generations of a
founder with $c$ copies, of viable cells with $d$ copies. The definition accepts every real $p$;
the probability model needs $0 < p < 1/N$ (`transition_pos_iff`).

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Methods, "The basic model" (the matrix $M$), and Results, "Mathematical analysis of
the basic model" ($M = I + pJ$), <https://doi.org/10.1371/journal.pcbi.1006447>. -/
noncomputable def transition (N : ℕ) (p : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + p • generator N

/-- **Characteristic polynomials of the missegregation generator.** The real polynomials
$P_0 = 1$, $P_1 = X + 1$ and
$P_n = (X + n) P_{n-1} - \frac{n(n-1)}{4} P_{n-2}$ for $n \ge 2$.
For every $N$, $P_N = \det(XI - J)$ is the characteristic polynomial of the $N \times N$
generator (`charpoly_generator`), and $P_N$ is monic of degree $N$ (`poly_monic_natDegree`). The
coefficient $\frac{n(n-1)}{4} = J_{n,n-1} J_{n-1,n}$ enters with the minus sign that the
expansion of the tridiagonal determinant along its last row gives.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Lemma 3 (I) for the matrix $J$ of Eq. (2), and Eq. (3),
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
noncomputable def poly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + 1
  | n + 2 => (X + C ((n : ℝ) + 2)) * poly (n + 1) -
      C (((n : ℝ) + 2) * ((n : ℝ) + 1) / 4) * poly n

/-- **Quasi-stationary weights.** For a real number $\alpha$, the vector $u \in \mathbb{R}^N$ with
$u_c = \frac{2^{c-1}}{c!} P_{c-1}(\alpha)$ for the copy numbers $c = 1, \dots, N$; at the index
`k : Fin N` it is $2^k P_k(\alpha) / (k+1)!$. Its first entry is $u_1 = 1$, and
$\frac{2^{c-1}}{c!} = 1 / \prod_{j=2}^{c} J_{j,j-1}$. When $\alpha$ is a root of $P_N$ it is a
left eigenvector of $J$ for $\alpha$ (`weight_vecMul_generator`); at the largest real root all its
entries are positive (`weight_pos`).

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Lemma 3 (II) and Theorem 4, <https://doi.org/10.1371/journal.pcbi.1006447>.
-/
noncomputable def weight (N : ℕ) (α : ℝ) : Fin N → ℝ :=
  fun k => 2 ^ (k : ℕ) / ((k : ℕ) + 1).factorial * (poly k).eval α

/-- **Quasi-stationary copy-number law.** For a real number $\alpha$, the vector
$v = u / \sum_{c=1}^{N} u_c$, where $u$ is `weight N α`. When $\alpha$ is the largest real root
of $P_N$, its entries are positive and sum to $1$ (`quasiStationary_pos`, `sum_quasiStationary`),
and $v_d$ is the limiting fraction of viable cells with $d$ copies (`tendsto_viableLaw`). It
depends only on $N$ and $\alpha$, not on $p$ or on the founder. If the sum vanishes, every entry
is $0$ by Lean's convention $x / 0 = 0$.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Theorem 4, <https://doi.org/10.1371/journal.pcbi.1006447>. -/
noncomputable def quasiStationary (N : ℕ) (α : ℝ) : Fin N → ℝ :=
  fun j => weight N α j / ∑ k, weight N α k

/-- **Copy-number law among viable cells.** For a founder with copy number $c$ (the index `i`) and
$g$ generations, the vector $d \mapsto (M^g)_{cd} / s_g(c)$ with
$s_g(c) = \sum_{e=1}^{N} (M^g)_{ce}$: the row of $M^g$ divided by its sum, which is the
fraction of viable cells with $d$ copies (the index `j`). If $s_g(c) = 0$, the value is $0$ by
Lean's convention $x / 0 = 0$.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, "Mathematical analysis of the basic model" (the $i$th row of $M^g$ divided by
$s_g(i)$), <https://doi.org/10.1371/journal.pcbi.1006447>. -/
noncomputable def viableLaw (N : ℕ) (p : ℝ) (i : Fin N) (g : ℕ) (j : Fin N) : ℝ :=
  (transition N p ^ g) i j / ∑ k, (transition N p ^ g) i k

/-- **Expected number of viable cells, one chromosome type.** For a founder with copy number $c$
(the index `i`), the number $2^g s_g(c)$ with $s_g(c) = \sum_{d=1}^{N} (M^g)_{cd}$: the expected
number of viable cells after $g$ generations when every viable cell divides each generation and
cells die only when this chromosome type leaves $\{1, \dots, N\}$. The factor $2^g$ is the number
of cells without deaths.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, "Mathematical analysis of the basic model",
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
noncomputable def viableCount (N : ℕ) (p : ℝ) (i : Fin N) (g : ℕ) : ℝ :=
  2 ^ g * ∑ j, (transition N p ^ g) i j

/-- **Expected number of viable cells, independent chromosome types.** For chromosome types indexed
by a finite type $\iota$ that missegregate independently with the same $N$ and $p$, and a founder
with copy number given by the index `n κ` for type `κ`, the number
$2^g \prod_{\kappa \in \iota} s_g(n_\kappa)$, with $s_g$ the row sums of $M^g$: the expected
number of viable cells after $g$ generations, a cell being dead as soon as one type leaves
$\{1, \dots, N\}$. Human cells have $23$ chromosome types.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, "Mathematical analysis of the basic model" (the number
$2^g \prod_{k=1}^{23} s_g(n_k)$), <https://doi.org/10.1371/journal.pcbi.1006447>. -/
noncomputable def viableCountProd (N : ℕ) (p : ℝ) {ι : Type*} [Fintype ι] (n : ι → Fin N)
    (g : ℕ) : ℝ :=
  2 ^ g * ∏ c, ∑ j, (transition N p ^ g) (n c) j

/-! ### Entries -/

/-- The entries of the generator as a function of the two zero-based indices. -/
private noncomputable def entry (i j : ℕ) : ℝ :=
  if i = j then -((i : ℝ) + 1) else if i + 1 = j ∨ j + 1 = i then ((i : ℝ) + 1) / 2 else 0

private theorem generator_apply_eq_entry {N : ℕ} (i j : Fin N) :
    generator N i j = entry i j := by
  simp [generator, entry]

/-- The entry `J_{ij}` split into its diagonal, superdiagonal and subdiagonal parts. -/
private theorem entry_eq (i j : ℕ) :
    entry i j = (if i = j then -((i : ℝ) + 1) else 0) +
      (if i + 1 = j then ((i : ℝ) + 1) / 2 else 0) +
      (if j + 1 = i then ((i : ℝ) + 1) / 2 else 0) := by
  unfold entry
  by_cases h : i = j
  · subst h; simp
  · by_cases h1 : i + 1 = j
    · have : ¬ j + 1 = i := by omega
      simp [h, h1, this]
    · by_cases h2 : j + 1 = i
      · simp [h, h1, h2]
      · simp [h, h1, h2]

/-- Column sums against a weight: `∑_{i<N} f(i) J_{ij}`. -/
private theorem sum_mul_entry (f : ℕ → ℝ) {N j : ℕ} (hj : j < N) :
    ∑ i ∈ Finset.range N, f i * entry i j =
      -((j : ℝ) + 1) * f j + (if j = 0 then 0 else f (j - 1) * ((j : ℝ) / 2)) +
        (if j + 1 < N then f (j + 1) * (((j : ℝ) + 2) / 2) else 0) := by
  simp only [entry_eq, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_range, hj, ite_true]
  rcases j with _ | m
  · simp only [Nat.add_one_ne_zero, ite_false, Finset.sum_const_zero]
    push_cast
    split_ifs <;> ring
  · have hm : m < N := by omega
    simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range, hm, ite_true,
      Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    push_cast
    split_ifs <;> ring

/-- Row sums: `∑_{j<N} J_{ij}`. -/
private theorem sum_entry {N i : ℕ} (hi : i < N) :
    ∑ j ∈ Finset.range N, entry i j =
      -((i : ℝ) + 1) + (if i + 1 < N then ((i : ℝ) + 1) / 2 else 0) +
        (if i = 0 then 0 else ((i : ℝ) + 1) / 2) := by
  simp only [entry_eq, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_range, hi, ite_true]
  rcases i with _ | m
  · simp
  · have hm : m < N := by omega
    simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range, hm, ite_true,
      Nat.add_one_ne_zero, ite_false]

theorem transition_apply {N : ℕ} (p : ℝ) (i j : Fin N) :
    transition N p i j = (if i = j then 1 else 0) + p * generator N i j := by
  simp [transition, Matrix.one_apply]

theorem transition_apply_self {N : ℕ} (p : ℝ) (i : Fin N) :
    transition N p i i = 1 - p * ((i : ℝ) + 1) := by
  simp [transition_apply, generator]
  ring

theorem transition_apply_of_adjacent {N : ℕ} (p : ℝ) {i j : Fin N}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    transition N p i j = p * ((i : ℝ) + 1) / 2 := by
  have hij : i ≠ j := fun e => by subst e; omega
  have hij' : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
  simp [transition_apply, generator, hij, hij', h]
  ring

theorem transition_apply_of_far {N : ℕ} (p : ℝ) {i j : Fin N}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : transition N p i j = 0 := by
  have hij : i ≠ j := fun e => by subst e; omega
  have hij' : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
  have h' : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
  simp [transition_apply, generator, hij, hij', h']

/-- **Entries of the viable transition matrix.** For $0 < p < 1/N$ and copy numbers
$c, d \in \{1, \dots, N\}$, the entry $M_{cd}$ is positive if and only if $|c - d| \le 1$: the
diagonal entries $1 - cp$ and the entries $cp/2$ next to the diagonal are positive, and all other
entries are $0$.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Methods, "The basic model", <https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem transition_pos_iff {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < 1 / N) (i j : Fin N) :
    0 < transition N p i j ↔ (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hpN' : p * N < 1 := by rwa [lt_div_iff₀ hN] at hpN
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  by_cases hij : i = j
  · subst hij
    rw [transition_apply_self]
    simp only [le_add_iff_nonneg_right, zero_le, and_self, iff_true, sub_pos]
    nlinarith
  · have hij' : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [transition_apply_of_adjacent p hadj]
      simp only [iff_true_intro (by positivity : (0 : ℝ) < p * ((i : ℝ) + 1) / 2), true_iff]
      omega
    · rw [transition_apply_of_far p (by omega)]
      simp only [lt_irrefl, false_iff]
      omega

theorem transition_nonneg {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < 1 / N) (i j : Fin N) :
    0 ≤ transition N p i j := by
  by_cases h : (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1
  · exact ((transition_pos_iff hp hpN i j).2 h).le
  · rw [transition_apply_of_far p (by omega)]

/-- **Row sums of the viable transition matrix.** For every real $p$ and copy number
$c \in \{1, \dots, N\}$,
$\sum_{d=1}^{N} M_{cd} = 1 - \frac{cp}{2} \left([c = 1] + [c = N]\right)$,
where $[\cdot]$ is $1$ if the condition holds and $0$ otherwise. For $N \ge 2$ the rows
$1 < c < N$ sum to $1$, and the rows $c = 1$ and $c = N$ sum to $1 - p/2$ and $1 - Np/2$, the
deficits being the mass sent to the dead states with $0$ and $N + 1$ copies; for $N = 1$ the single
row sums to $1 - p$. See `sum_transition_row_le_one` and `sum_transition_row_lt_one`.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Methods, "The basic model" (the matrix $M'$ with the absorbing state),
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem sum_transition_row {N : ℕ} (p : ℝ) (i : Fin N) :
    ∑ j, transition N p i j =
      1 - p * ((i : ℝ) + 1) / 2 *
        ((if (i : ℕ) = 0 then 1 else 0) + (if (i : ℕ) + 1 = N then 1 else 0)) := by
  simp only [transition_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.mul_sum, generator_apply_eq_entry]
  rw [Fin.sum_univ_eq_sum_range (fun j => entry i j) N, sum_entry i.isLt]
  have := i.isLt
  split_ifs <;> first | omega | ring

theorem sum_transition_row_le_one {N : ℕ} {p : ℝ} (hp : 0 ≤ p) (i : Fin N) :
    ∑ j, transition N p i j ≤ 1 := by
  rw [sum_transition_row]
  have : 0 ≤ p * ((i : ℝ) + 1) / 2 *
      ((if (i : ℕ) = 0 then 1 else 0) + (if (i : ℕ) + 1 = N then 1 else 0)) := by
    have := (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))
    split_ifs <;> positivity
  linarith

theorem sum_transition_row_lt_one {N : ℕ} {p : ℝ} (hp : 0 < p) {i : Fin N}
    (hi : (i : ℕ) = 0 ∨ (i : ℕ) + 1 = N) : ∑ j, transition N p i j < 1 := by
  rw [sum_transition_row]
  have : 0 < p * ((i : ℝ) + 1) / 2 *
      ((if (i : ℕ) = 0 then 1 else 0) + (if (i : ℕ) + 1 = N then 1 else 0)) := by
    have := (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))
    rcases hi with hi | hi <;> split_ifs <;> first | omega | positivity
  linarith

/-! ### The characteristic polynomial -/

theorem eval_poly_zero (x : ℝ) : (poly 0).eval x = 1 := by simp [poly]

theorem eval_poly_one (x : ℝ) : (poly 1).eval x = x + 1 := by simp [poly]

theorem eval_poly_add_two (n : ℕ) (x : ℝ) :
    (poly (n + 2)).eval x = (x + ((n : ℝ) + 2)) * (poly (n + 1)).eval x -
      ((n : ℝ) + 2) * ((n : ℝ) + 1) / 4 * (poly n).eval x := by
  simp [poly]

private theorem neg_one_pow_add_self {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ (n + n) = 1 := by
  rw [← two_mul, pow_mul]; simp

private theorem neg_one_pow_succ_add_self {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ (n + 1 + n) = -1 := by
  rw [show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]; simp

/-- Determinant of a tridiagonal matrix, expanded along its last row. -/
private theorem det_tridiagonal {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hA : ∀ i j : Fin (n + 2), (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → A i j = 0) :
    A.det = A (Fin.last _) (Fin.last _) * (A.submatrix Fin.castSucc Fin.castSucc).det -
      A (Fin.last _) (Fin.last n).castSucc * A (Fin.last n).castSucc (Fin.last _) *
        ((A.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_row A (Fin.last _), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero (fun k _ => by
      rw [hA _ _ (Or.inr (by simp only [Fin.val_castSucc, Fin.val_last]; omega))]; simp)]
  set C := A.submatrix (Fin.last (n + 1)).succAbove (Fin.last n).castSucc.succAbove with hCdef
  have hC : C.det = A (Fin.last n).castSucc (Fin.last _) *
      ((A.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc Fin.castSucc).det := by
    rw [det_succ_column C (Fin.last n), Fin.sum_univ_castSucc,
      Finset.sum_eq_zero (fun k _ => by
        simp only [hCdef, submatrix_apply, Fin.succAbove_last, Fin.succAbove_castSucc_self,
          Fin.succ_last]
        rw [hA _ _ (Or.inl (by simp only [Fin.val_castSucc, Fin.val_last]; omega))]; simp)]
    have hsub : C.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
        (A.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc Fin.castSucc := by
      ext k m
      simp [hCdef, Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last m)]
    rw [hsub]
    simp only [hCdef, submatrix_apply, Fin.succAbove_last, Fin.succAbove_castSucc_self,
      Fin.succ_last, Fin.val_last, neg_one_pow_add_self, one_mul, zero_add]
  rw [hC]
  simp only [Fin.succAbove_last, Fin.val_castSucc, Fin.val_last, neg_one_pow_add_self,
    neg_one_pow_succ_add_self, zero_add]
  ring

private theorem charmatrix_generator_submatrix (n : ℕ) :
    (charmatrix (generator (n + 1))).submatrix Fin.castSucc Fin.castSucc =
      charmatrix (generator n) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [generator]
  · have h' : Fin.castSucc i ≠ Fin.castSucc j := fun e => h (Fin.castSucc_injective _ e)
    simp [charmatrix_apply_ne _ _ _ h, charmatrix_apply_ne _ _ _ h', generator]

/-- **Characteristic polynomial of the missegregation generator.** For every $N$, the
characteristic polynomial $\det(XI - J)$ of the $N \times N$ generator is $P_N$. Both sides are
$1$ for $N = 0$. The proof expands the tridiagonal determinant along its last row.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Lemma 3 (I) for the matrix $J$ of Eq. (2),
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem charpoly_generator : ∀ N : ℕ, (generator N).charpoly = poly N
  | 0 => by simp [poly, charpoly_isEmpty]
  | 1 => by
    rw [charpoly, det_unique]
    simp [generator, poly]
  | n + 2 => by
    rw [charpoly, det_tridiagonal, charmatrix_generator_submatrix,
      charmatrix_generator_submatrix, ← charpoly, ← charpoly, charpoly_generator (n + 1),
      charpoly_generator n]
    · apply Polynomial.funext
      intro x
      have h1 : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
      simp [charmatrix_apply_ne _ _ _ h1.symm, generator, eval_poly_add_two]
      ring
    · intro i j hij
      have hne : i ≠ j := fun e => by subst e; omega
      have hne' : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
      have hadj : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
      simp [charmatrix_apply_ne _ _ _ hne, generator, hne', hadj]

theorem det_scalar_sub_generator (N : ℕ) (x : ℝ) :
    (scalar (Fin N) x - generator N).det = (poly N).eval x := by
  rw [← eval_charpoly, charpoly_generator]

/-- **The eighth polynomial.** The characteristic polynomial of $J$ for $N = 8$ is
$P_8 = X^8 + 36X^7 + 504X^6 + 3528X^5 + 13230X^4 + 26460X^3 + 26460X^2 + 11340X + \frac{2835}{2}$.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, the example after Eq. (3), <https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem poly_eight :
    poly 8 = X ^ 8 + 36 * X ^ 7 + 504 * X ^ 6 + 3528 * X ^ 5 + 13230 * X ^ 4 + 26460 * X ^ 3 +
      26460 * X ^ 2 + 11340 * X + C (2835 / 2) := by
  apply Polynomial.funext
  intro x
  norm_num [eval_poly_add_two, eval_poly_one, eval_poly_zero]
  ring

/-! ### Left eigenvectors -/

/-- The weights indexed by zero-based natural numbers. -/
private noncomputable def w (α : ℝ) (k : ℕ) : ℝ := 2 ^ k / ((k + 1).factorial : ℝ) * (poly k).eval α

/-- The three-term relation `vJ = αv` in column `j`, with no truncation. -/
private theorem w_column (α : ℝ) (j : ℕ) :
    -((j : ℝ) + 1) * w α j + (if j = 0 then 0 else w α (j - 1) * ((j : ℝ) / 2)) +
      w α (j + 1) * (((j : ℝ) + 2) / 2) = α * w α j := by
  rcases j with _ | m
  · simp [w, eval_poly_zero, eval_poly_one]
  · simp only [w, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [show m + 1 + 1 = m + 2 by ring, eval_poly_add_two]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- **Left eigenvectors of the generator.** If $\alpha$ is a real root of $P_N$, then
$u J = \alpha u$ for $u$ = `weight N α`, that is $\sum_{c=1}^{N} u_c J_{cd} = \alpha u_d$ for
every $d$. The column equations
$\frac{d-1}{2} u_{d-1} - d\, u_d + \frac{d+1}{2} u_{d+1} = \alpha u_d$
are the recurrence of $P_n$, and the last column uses $P_N(\alpha) = 0$. For $N \ge 1$ the
vector $u$ is nonzero (`weight_ne_zero`).

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Lemma 3 (II), <https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem weight_vecMul_generator {N : ℕ} {α : ℝ} (hα : (poly N).eval α = 0) :
    weight N α ᵥ* generator N = α • weight N α := by
  funext j
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin N, weight N α i * generator N i j = w α i * entry i j := fun i => by
    simp [weight, w, generator_apply_eq_entry]
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Fin.sum_univ_eq_sum_range (fun i => w α i * entry i j) N, sum_mul_entry _ j.isLt]
  have hw : weight N α j = w α j := rfl
  rw [hw, ← w_column α j]
  by_cases h : (j : ℕ) + 1 < N
  · simp [h]
  · have hN : (j : ℕ) + 1 = N := by omega
    have hzero : w α (j + 1) = 0 := by simp [w, hN, hα]
    simp [h, hzero]

/-- **Left eigenvectors of the viable transition matrix do not depend on the missegregation
rate.** If $\alpha$ is a real root of $P_N$, then for every real $p$ the vector $u$ = `weight N α`,
which does not involve $p$, satisfies $u M = (1 + p\alpha) u$ for $M = I + pJ$.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, proof of Theorem 2, <https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem weight_vecMul_transition {N : ℕ} {α : ℝ} (hα : (poly N).eval α = 0) (p : ℝ) :
    weight N α ᵥ* transition N p = (1 + p * α) • weight N α := by
  rw [transition, vecMul_add, vecMul_one, vecMul_smul, weight_vecMul_generator hα, smul_smul,
    add_smul, one_smul]

theorem weight_zero {N : ℕ} (α : ℝ) (hN : 0 < N) : weight N α ⟨0, hN⟩ = 1 := by
  simp [weight, eval_poly_zero]

theorem weight_ne_zero {N : ℕ} (α : ℝ) (hN : 0 < N) : weight N α ≠ 0 := fun h => by
  have := congrFun h ⟨0, hN⟩
  rw [weight_zero α hN] at this
  exact one_ne_zero this

/-! ### The largest root -/

theorem poly_monic_natDegree : ∀ n : ℕ, (poly n).Monic ∧ (poly n).natDegree = n
  | 0 => by simp [poly]
  | 1 => by
    simp only [poly]
    exact ⟨by simpa using monic_X_add_C (1 : ℝ), by simp⟩
  | n + 2 => by
    obtain ⟨h1, d1⟩ := poly_monic_natDegree (n + 1)
    obtain ⟨h0, d0⟩ := poly_monic_natDegree n
    have hm : ((X + C ((n : ℝ) + 2)) * poly (n + 1)).Monic := (monic_X_add_C _).mul h1
    have hd : ((X + C ((n : ℝ) + 2)) * poly (n + 1)).natDegree = n + 2 := by
      rw [(monic_X_add_C _).natDegree_mul h1, natDegree_X_add_C, d1]; ring
    have hc : (((n : ℝ) + 2) * ((n : ℝ) + 1) / 4) ≠ 0 := by positivity
    have hlt : (C (((n : ℝ) + 2) * ((n : ℝ) + 1) / 4) * poly n).natDegree <
        ((X + C ((n : ℝ) + 2)) * poly (n + 1)).natDegree := by
      rw [natDegree_C_mul hc, d0, hd]; omega
    have hlt' : (C (((n : ℝ) + 2) * ((n : ℝ) + 1) / 4) * poly n).degree <
        ((X + C ((n : ℝ) + 2)) * poly (n + 1)).degree :=
      degree_lt_degree hlt
    rw [poly]
    exact ⟨hm.sub_of_left hlt', by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hd]⟩

private theorem tendsto_poly (n : ℕ) : Tendsto (poly (n + 1)).eval atTop atTop := by
  obtain ⟨hm, hd⟩ := poly_monic_natDegree (n + 1)
  refine tendsto_atTop_of_leadingCoeff_nonneg (P := poly (n + 1)) ?_
    (by rw [hm.leadingCoeff]; exact zero_le_one)
  rw [degree_eq_natDegree hm.ne_zero, hd]
  exact_mod_cast Nat.succ_pos n

/-- A polynomial tending to `+∞` is positive beyond its largest root. -/
private theorem pos_of_lt {P : ℝ[X]} (hP : Tendsto P.eval atTop atTop) {b x : ℝ}
    (hb : ∀ y, b < y → P.eval y ≠ 0) (hx : b < x) : 0 < P.eval x := by
  by_contra h
  push Not at h
  rcases h.lt_or_eq with h | h
  · obtain ⟨R, hR⟩ := eventually_atTop.1 (hP.eventually (eventually_gt_atTop 0))
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo (le_max_right R x) P.continuous.continuousOn
      ⟨h, hR _ (le_max_left R x)⟩
    exact hb y (hx.trans hy.1) hy0
  · exact hb x hx h

private theorem root_aux : ∀ n : ℕ, ∃ a : ℝ, (poly (n + 1)).eval a = 0 ∧
    (∀ x, a < x → 0 < (poly (n + 1)).eval x) ∧ ∀ k ≤ n, ∀ x, a ≤ x → 0 < (poly k).eval x
  | 0 => ⟨-1, by simp [eval_poly_one], fun x hx => by rw [eval_poly_one]; linarith,
      fun k hk x _ => by rw [Nat.le_zero.1 hk, eval_poly_zero]; exact one_pos⟩
  | n + 1 => by
    obtain ⟨a, ha0, hapos, hk⟩ := root_aux n
    change ∃ b : ℝ, (poly (n + 2)).eval b = 0 ∧ (∀ x, b < x → 0 < (poly (n + 2)).eval x) ∧
      ∀ k ≤ n + 1, ∀ x, b ≤ x → 0 < (poly k).eval x
    have hneg : (poly (n + 2)).eval a < 0 := by
      rw [eval_poly_add_two, ha0]
      have h1 := hk n le_rfl a le_rfl
      have hc : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 1) / 4 := by positivity
      nlinarith
    have ht := tendsto_poly (n + 1)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop 0))
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo (le_max_right R a)
      (poly (n + 2)).continuous.continuousOn ⟨hneg, hR _ (le_max_left R a)⟩
    have hne : poly (n + 2) ≠ 0 := (poly_monic_natDegree _).1.ne_zero
    have hrT : r ∈ (poly (n + 2)).roots.toFinset := by simp [hne, hr0]
    set b := (poly (n + 2)).roots.toFinset.max' ⟨r, hrT⟩ with hbdef
    have hbT : b ∈ (poly (n + 2)).roots.toFinset := Finset.max'_mem _ _
    have hrb : r ≤ b := Finset.le_max' _ _ hrT
    have hb0 : (poly (n + 2)).eval b = 0 := by simpa [hne] using hbT
    have hbig : ∀ y, b < y → (poly (n + 2)).eval y ≠ 0 := fun y hy hy0 => by
      have : y ∈ (poly (n + 2)).roots.toFinset := by simp [hne, hy0]
      exact absurd (Finset.le_max' _ _ this) (not_le.2 hy)
    refine ⟨b, hb0, fun x hx => pos_of_lt ht hbig hx, fun k hk' x hx => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hk' | rfl
    · exact hk k (by omega) x (by linarith [hr.1])
    · exact hapos x (by linarith [hr.1])

/-- **Existence of the largest real root.** For $N \ge 1$ the set of real roots of $P_N$ has a
greatest element.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Theorem 4 (the largest root $\alpha$ of $P_N$),
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem exists_isGreatest_root {N : ℕ} (hN : 0 < N) :
    ∃ α : ℝ, IsGreatest {x | (poly N).eval x = 0} α := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨a, ha0, hapos, -⟩ := root_aux n
  exact ⟨a, ha0, fun x hx => le_of_not_gt fun h => (hapos x h).ne' hx⟩

private theorem isGreatest_root_spec {N : ℕ} {α : ℝ}
    (hα : IsGreatest {x | (poly N).eval x = 0} α) :
    ∃ n, N = n + 1 ∧ (∀ x, α < x → 0 < (poly N).eval x) ∧
      ∀ k < N, ∀ x, α ≤ x → 0 < (poly k).eval x := by
  have hN : N ≠ 0 := by
    rintro rfl
    have h := hα.1
    simp [eval_poly_zero] at h
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨a, ha0, hapos, hk⟩ := root_aux n
  have hle : a ≤ α := hα.2 ha0
  have hge : α ≤ a := le_of_not_gt fun h => (hapos α h).ne' hα.1
  obtain rfl : α = a := le_antisymm hge hle
  exact ⟨n, rfl, hapos, fun k hk' x hx => hk k (by omega) x hx⟩

/-- **Positivity of the weights at the largest root.** If $\alpha$ is the largest real root of
$P_N$, then every entry of $u$ = `weight N α` is positive, because $P_k(\alpha) > 0$ for
$k < N$: the largest real roots of $P_1, P_2, \dots, P_N$ increase strictly, and each $P_k$ is
positive to the right of its largest real root.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Theorem 4 ($u$ is the left eigenvector with nonnegative entries for the
largest eigenvalue), <https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem weight_pos {N : ℕ} {α : ℝ} (hα : IsGreatest {x | (poly N).eval x = 0} α) (k : Fin N) :
    0 < weight N α k := by
  obtain ⟨n, -, -, hk⟩ := isGreatest_root_spec hα
  exact mul_pos (by positivity) (hk k k.isLt α le_rfl)

/-! ### Primitivity and the Perron–Frobenius eigenvalue -/

private theorem transition_pow_pos {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < 1 / N) :
    ∀ g : ℕ, ∀ i j : Fin N, (i : ℕ) ≤ j + g → (j : ℕ) ≤ i + g →
      0 < (transition N p ^ g) i j
  | 0, i, j, h1, h2 => by
    obtain rfl : i = j := Fin.ext (by omega)
    simp
  | g + 1, i, j, h1, h2 => by
    have hnn := pow_apply_nonneg (fun i j => transition_nonneg hp hpN i j) g
    obtain ⟨l, hl1, hl2⟩ : ∃ l : Fin N, 0 < (transition N p ^ g) i l ∧
        0 < transition N p l j := by
      by_cases hA : (i : ℕ) ≤ j + g ∧ (j : ℕ) ≤ i + g
      · exact ⟨j, transition_pow_pos hp hpN g i j hA.1 hA.2,
          (transition_pos_iff hp hpN j j).2 (by omega)⟩
      · by_cases hB : (j : ℕ) < i
        · exact ⟨⟨j + 1, by omega⟩, transition_pow_pos hp hpN g _ _ (by simp; omega)
            (by simp; omega), (transition_pos_iff hp hpN _ _).2 (by simp; omega)⟩
        · exact ⟨⟨j - 1, by omega⟩, transition_pow_pos hp hpN g _ _ (by simp; omega)
            (by simp; omega), (transition_pos_iff hp hpN _ _).2 (by simp; omega)⟩
    rw [pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hl1 hl2)
      (Finset.single_le_sum (f := fun l => (transition N p ^ g) i l * transition N p l j)
        (fun l _ => mul_nonneg (hnn i l) (transition_nonneg hp hpN l j)) (Finset.mem_univ l))

/-- **The viable transition matrix is primitive.** For $0 < p < 1/N$, the matrix $M$ is entrywise
nonnegative and $M^{N+1}$ is entrywise positive, since $(M^g)_{cd} > 0$ whenever
$|c - d| \le g$: the chain is irreducible and aperiodic on the viable states.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, "Mathematical analysis of the basic model" (irreducibility on the
non-absorbing states), <https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem isPrimitive_transition {N : ℕ} {p : ℝ} (hp : 0 < p) (hpN : p < 1 / N) :
    (transition N p).IsPrimitive :=
  ⟨transition_nonneg hp hpN, N + 1, Nat.succ_pos N,
    fun i j => transition_pow_pos hp hpN _ i j (by omega) (by omega)⟩

/-- The Perron–Frobenius data of `M`: a positive right eigenvector for `1 + pα`. -/
private theorem perron_data {N : ℕ} {p α : ℝ} (hp : 0 < p) (hpN : p < 1 / N)
    (hα : IsGreatest {x | (poly N).eval x = 0} α) :
    ∃ h : Fin N → ℝ, (∀ i, 0 < h i) ∧ transition N p *ᵥ h = (1 + p * α) • h ∧
      0 < 1 + p * α ∧
      ∀ μ : ℂ, (μ • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (transition N p).map Complex.ofReal).det = 0 → ‖μ‖ ≤ 1 + p * α := by
  obtain ⟨n, rfl, -, -⟩ := isGreatest_root_spec hα
  obtain ⟨r, h, hr, hpos, hMh, hspec⟩ :=
    (isPrimitive_transition hp hpN).isIrreducible.perron_frobenius
  have huM := weight_vecMul_transition hα.1 p
  have hu := weight_pos hα
  have hdot : 0 < weight (n + 1) α ⬝ᵥ h :=
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hpos i)) Finset.univ_nonempty
  have key := dotProduct_mulVec (weight (n + 1) α) (transition (n + 1) p) h
  rw [hMh, huM, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at key
  have hr' : r = 1 + p * α := mul_right_cancel₀ hdot.ne' key
  subst hr'
  exact ⟨h, hpos, hMh, hr, hspec⟩

/-! ### Doob transform -/

/-- The Doob transform `P_{ij} = M_{ij} h_j / (r h_i)` of `M` by a right eigenvector `h`. -/
private noncomputable def doob {S : Type*} (M : Matrix S S ℝ) (h : S → ℝ) (r : ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun i j => M i j * h j / (r * h i)

private theorem doob_pow {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    {h : S → ℝ} {r : ℝ} (hh : ∀ i, h i ≠ 0) (hr : r ≠ 0) :
    ∀ (g : ℕ) (i j : S), (doob M h r ^ g) i j = (M ^ g) i j * h j / (r ^ g * h i)
  | 0, i, j => by
    by_cases hij : i = j
    · subst hij; simp [hh i]
    · simp [hij]
  | g + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [doob_pow M hh hr g i l]
    simp only [doob, of_apply]
    field_simp [hh i, hh l]
    ring

/-- **Quasi-stationary limit of a primitive nonnegative matrix.** If `M` is primitive with a
positive right eigenvector `h` and a positive left eigenvector `u` for the eigenvalue `r > 0`,
the normalized rows of `M^g` tend to `u / ∑ u`, and the row-sum ratios tend to `r`. -/
private theorem doob_limits {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hprim : M.IsPrimitive) {h u : S → ℝ} {r : ℝ} (hr : 0 < r) (hh : ∀ i, 0 < h i)
    (hu : ∀ i, 0 < u i) (hMh : M *ᵥ h = r • h) (huM : u ᵥ* M = r • u) (i : S) :
    (∀ j, Tendsto (fun g => (M ^ g) i j / ∑ k, (M ^ g) i k) atTop (𝓝 (u j / ∑ k, u k))) ∧
      Tendsto (fun g => (∑ k, (M ^ (g + 1)) i k) / ∑ k, (M ^ g) i k) atTop (𝓝 r) := by
  have hne : Nonempty S := ⟨i⟩
  have hh0 : ∀ i, h i ≠ 0 := fun i => (hh i).ne'
  set P := doob M h r with hPdef
  set Z := ∑ k, u k * h k with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun k _ => mul_pos (hu k) (hh k)) Finset.univ_nonempty
  set π : S → ℝ := fun k => u k * h k / Z with hπ
  have hP : P ∈ rowStochastic ℝ S := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · exact div_nonneg (mul_nonneg (hprim.nonneg a b) (hh b).le) (mul_pos hr (hh a)).le
    · have := congrFun hMh a
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      simp only [hPdef, doob, of_apply, ← Finset.sum_div, this]
      field_simp [hh0 a, hr.ne']
  have hPprim : P.IsPrimitive := by
    obtain ⟨-, k, hk, hpos⟩ := hprim
    refine ⟨fun a b => (mem_rowStochastic_iff_sum.1 hP).1 a b, k, hk, fun a b => ?_⟩
    rw [hPdef, doob_pow M hh0 hr.ne']
    exact div_pos (mul_pos (hpos a b) (hh b)) (mul_pos (pow_pos hr k) (hh a))
  have hπ0 : ∀ y, 0 ≤ π y := fun y => div_nonneg (mul_nonneg (hu y).le (hh y).le) hZpos.le
  have hπ1 : ∑ y, π y = 1 := by
    simp only [hπ, ← Finset.sum_div, ← hZ]
    exact div_self hZpos.ne'
  have hstat : π ᵥ* P = π := by
    funext b
    have := congrFun huM b
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [vecMul, dotProduct, hπ, hPdef, doob, of_apply]
    have hsum : ∑ a, u a * h a / Z * (M a b * h b / (r * h a)) =
        (∑ a, u a * M a b) * (h b / (r * Z)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp [hh0 a, hr.ne', hZpos.ne']
    rw [hsum, this]
    field_simp [hr.ne', hZpos.ne']
  have hlim : ∀ k, Tendsto (fun g => (P ^ g) i k / h k) atTop (𝓝 (u k / Z)) := fun k => by
    have := (MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply hP hPprim
      hπ0 hπ1 hstat i k).div_const (h k)
    convert this using 2
    simp only [hπ]
    field_simp [hh0 k]
  have hM : ∀ g k, (M ^ g) i k = r ^ g * h i * ((P ^ g) i k / h k) := fun g k => by
    rw [hPdef, doob_pow M hh0 hr.ne']
    field_simp [hh0 i, hh0 k, pow_ne_zero g hr.ne']
  have hsumM : ∀ g, ∑ k, (M ^ g) i k = r ^ g * h i * ∑ k, (P ^ g) i k / h k := fun g => by
    simp only [hM, Finset.mul_sum]
  have hc : ∀ g, r ^ g * h i ≠ 0 := fun g => mul_ne_zero (pow_ne_zero g hr.ne') (hh0 i)
  have hS : Tendsto (fun g => ∑ k, (P ^ g) i k / h k) atTop (𝓝 (∑ k, u k / Z)) :=
    tendsto_finsetSum _ fun k _ => hlim k
  have hSpos : (∑ k, u k / Z) ≠ 0 :=
    (Finset.sum_pos (fun k _ => div_pos (hu k) hZpos) Finset.univ_nonempty).ne'
  refine ⟨fun j => ?_, ?_⟩
  · have hfun : (fun g => (M ^ g) i j / ∑ k, (M ^ g) i k) =
        fun g => ((P ^ g) i j / h j) / ∑ k, (P ^ g) i k / h k := by
      funext g
      rw [hM g j, hsumM g, mul_div_mul_left _ _ (hc g)]
    rw [hfun]
    have := (hlim j).div hS hSpos
    convert this using 2
    rw [← Finset.sum_div, div_div_div_cancel_right₀ hZpos.ne']
  · have hfun : (fun g => (∑ k, (M ^ (g + 1)) i k) / ∑ k, (M ^ g) i k) =
        fun g => r * ((∑ k, (P ^ (g + 1)) i k / h k) / ∑ k, (P ^ g) i k / h k) := by
      funext g
      rw [hsumM, hsumM, pow_succ]
      field_simp [hh0 i, pow_ne_zero g hr.ne']
    rw [hfun]
    have := (hS.comp (tendsto_add_atTop_nat 1)).div hS hSpos
    simpa [div_self hSpos] using this.const_mul r

/-! ### The quasi-stationary law -/

/-- **Quasi-stationary copy-number distribution.** Let $0 < p < 1/N$ and let $\alpha$ be the largest
real root of $P_N$. For all copy numbers $c, d \in \{1, \dots, N\}$ (the indices `i`, `j`),
$(M^g)_{cd} / \sum_{e=1}^{N} (M^g)_{ce} \to v_d = u_d / \sum_{e=1}^{N} u_e$ as $g \to \infty$,
with $u_e = \frac{2^{e-1}}{e!} P_{e-1}(\alpha)$. The limit depends neither on the founder $c$ nor
on $p$. The proof takes the positive right eigenvector $h$ of $M$ that the Perron–Frobenius
theorem gives, shows that its eigenvalue is $1 + p\alpha$ by pairing it with the positive left
eigenvector $u$, and applies the convergence theorem for primitive stochastic matrices to the
Doob transform $M_{cd} h_d / ((1 + p\alpha) h_c)$, whose stationary law is
$u_d h_d / \sum_e u_e h_e$.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Lemma 1, Theorem 2 and Theorem 4,
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem tendsto_viableLaw {N : ℕ} {p α : ℝ} (hp : 0 < p) (hpN : p < 1 / N)
    (hα : IsGreatest {x | (poly N).eval x = 0} α) (i j : Fin N) :
    Tendsto (fun g => viableLaw N p i g j) atTop
      (𝓝 (quasiStationary N α j)) := by
  obtain ⟨h, hh, hMh, hr, -⟩ := perron_data hp hpN hα
  exact (doob_limits (isPrimitive_transition hp hpN) hr hh (weight_pos hα) hMh
    (weight_vecMul_transition hα.1 p) i).1 j

private theorem tendsto_rowSum_ratio {N : ℕ} {p α : ℝ} (hp : 0 < p) (hpN : p < 1 / N)
    (hα : IsGreatest {x | (poly N).eval x = 0} α) (i : Fin N) :
    Tendsto (fun g => (∑ k, (transition N p ^ (g + 1)) i k) / ∑ k, (transition N p ^ g) i k)
      atTop (𝓝 (1 + p * α)) := by
  obtain ⟨h, hh, hMh, hr, -⟩ := perron_data hp hpN hα
  exact (doob_limits (isPrimitive_transition hp hpN) hr hh (weight_pos hα) hMh
    (weight_vecMul_transition hα.1 p) i).2

private theorem two_pow_ratio (g : ℕ) (a b : ℝ) :
    2 ^ (g + 1) * a / (2 ^ g * b) = 2 * (a / b) := by
  rw [pow_succ, mul_comm (2 ^ g) 2, mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero g two_ne_zero)]

/-- **Limiting growth rate, one chromosome type.** Let $0 < p < 1/N$ and let $\alpha$ be the largest
real root of $P_N$. For every founder copy number $c$, the expected numbers of viable cells
$2^g s_g(c)$ satisfy $2^{g+1} s_{g+1}(c) / (2^g s_g(c)) \to 2(1 + p\alpha)$ as $g \to \infty$.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, the limiting growth rate after Theorem 4, for one chromosome type,
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem tendsto_viableCount_ratio {N : ℕ} {p α : ℝ} (hp : 0 < p) (hpN : p < 1 / N)
    (hα : IsGreatest {x | (poly N).eval x = 0} α) (i : Fin N) :
    Tendsto (fun g => viableCount N p i (g + 1) / viableCount N p i g) atTop
      (𝓝 (2 * (1 + p * α))) := by
  simp only [viableCount, two_pow_ratio]
  exact (tendsto_rowSum_ratio hp hpN hα i).const_mul 2

/-- **Limiting growth rate, independent chromosome types.** Let $0 < p < 1/N$ and let $\alpha$ be
the largest real root of $P_N$. For chromosome types indexed by a finite type $\iota$ and every
founder, the expected numbers of viable cells $2^g \prod_{\kappa} s_g(n_\kappa)$ grow asymptotically
by the factor $2(1 + p\alpha)^{|\iota|}$ per generation, which is $2(1 + p\alpha)^{23}$ for the $23$
human chromosome types.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, the limiting growth rate $2(1 + p\alpha)^{23}$ after Theorem 4,
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem tendsto_viableCountProd_ratio {N : ℕ} {p α : ℝ} (hp : 0 < p) (hpN : p < 1 / N)
    (hα : IsGreatest {x | (poly N).eval x = 0} α) {ι : Type*} [Fintype ι] (n : ι → Fin N) :
    Tendsto (fun g => viableCountProd N p n (g + 1) / viableCountProd N p n g) atTop
      (𝓝 (2 * (1 + p * α) ^ Fintype.card ι)) := by
  simp only [viableCountProd, two_pow_ratio, ← Finset.prod_div_distrib]
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact (tendsto_finsetProd _ fun c _ => tendsto_rowSum_ratio hp hpN hα (n c)).const_mul 2

/-- **The largest eigenvalue of the viable transition matrix.** Let $0 < p < 1/N$ and let $\alpha$
be the largest real root of $P_N$. Every complex number $\mu$ with $\det(\mu I - M) = 0$ satisfies
$|\mu| \le 1 + p\alpha$, and $1 + p\alpha$ is itself an eigenvalue of $M$, with the positive left
eigenvector `weight N α` (`weight_vecMul_transition`).

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, after Theorem 4 ($1 + p\alpha$ is the largest eigenvalue of $M$),
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem norm_le_of_det_transition_eq_zero {N : ℕ} {p α : ℝ} (hp : 0 < p) (hpN : p < 1 / N)
    (hα : IsGreatest {x | (poly N).eval x = 0} α) (μ : ℂ)
    (hμ : (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (transition N p).map Complex.ofReal).det = 0) :
    ‖μ‖ ≤ 1 + p * α :=
  (perron_data hp hpN hα).choose_spec.2.2.2 μ hμ

/-- **The largest eigenvalue of the generator.** If $\alpha$ is the largest real root of $P_N$, then
every complex number $\mu$ with $\det(\mu I - J) = 0$ has real part at most $\alpha$, and
$\alpha$ is itself an eigenvalue of $J$, since $\det(\alpha I - J) = P_N(\alpha) = 0$
(`det_scalar_sub_generator`).

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Theorem 4 ($\alpha$ is the largest eigenvalue of $J$, equivalently the
largest root of $P_N$), <https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem re_le_of_det_generator_eq_zero {N : ℕ} {α : ℝ}
    (hα : IsGreatest {x | (poly N).eval x = 0} α) (μ : ℂ)
    (hμ : (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (generator N).map Complex.ofReal).det = 0) :
    μ.re ≤ α := by
  obtain ⟨n, rfl, -, -⟩ := isGreatest_root_spec hα
  set p : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hpdef
  have hp : 0 < p := by positivity
  have hpN : p < 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [hpdef]; push_cast
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hmat : ((1 + (p : ℂ) * μ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
      (transition (n + 1) p).map Complex.ofReal) =
      (p : ℂ) • (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
        (generator (n + 1)).map Complex.ofReal) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [transition_apply]; ring
    · simp [transition_apply, hab, Matrix.one_apply_ne hab]
  have hdet : ((1 + (p : ℂ) * μ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
      (transition (n + 1) p).map Complex.ofReal).det = 0 := by
    rw [hmat, det_smul, hμ, mul_zero]
  have hnorm := norm_le_of_det_transition_eq_zero hp hpN hα _ hdet
  have hre := Complex.re_le_norm (1 + (p : ℂ) * μ)
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  nlinarith

/-! ### Shape of the quasi-stationary law -/

theorem root_neg {N : ℕ} {α : ℝ} (hα : IsGreatest {x | (poly N).eval x = 0} α) : α < 0 := by
  obtain ⟨n, rfl, -, -⟩ := isGreatest_root_spec hα
  have hu := weight_pos hα
  have hJ := weight_vecMul_generator hα.1
  have hsum : ∑ j, (weight (n + 1) α ᵥ* generator (n + 1)) j =
      ∑ i, weight (n + 1) α i * ∑ j, generator (n + 1) i j := by
    simp only [vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hJ] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hrow : ∀ i : Fin (n + 1), ∑ j, generator (n + 1) i j =
      -((i : ℝ) + 1) + (if (i : ℕ) + 1 < n + 1 then ((i : ℝ) + 1) / 2 else 0) +
        (if (i : ℕ) = 0 then 0 else ((i : ℝ) + 1) / 2) := fun i => by
    simp only [generator_apply_eq_entry]
    rw [Fin.sum_univ_eq_sum_range (fun j => entry i j) (n + 1), sum_entry i.isLt]
  have hle : ∀ i ∈ Finset.univ, weight (n + 1) α i * ∑ j, generator (n + 1) i j ≤ 0 :=
    fun i _ => by
      refine mul_nonpos_of_nonneg_of_nonpos (hu i).le ?_
      rw [hrow i]
      split_ifs <;> linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
  have hlt : weight (n + 1) α 0 * ∑ j, generator (n + 1) 0 j < 0 := by
    refine mul_neg_of_pos_of_neg (hu 0) ?_
    rw [hrow 0]
    simp only [Fin.val_zero, Nat.cast_zero, ite_true]
    split_ifs <;> norm_num
  have hneg : ∑ i, weight (n + 1) α i * ∑ j, generator (n + 1) i j < ∑ _i : Fin (n + 1), 0 :=
    Finset.sum_lt_sum hle ⟨0, Finset.mem_univ _, hlt⟩
  rw [Finset.sum_const_zero, ← hsum] at hneg
  have hpos : 0 < ∑ j, weight (n + 1) α j := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  nlinarith

/-- The weights decrease strictly along `ℕ`, as long as they are positive. -/
private theorem w_succ_lt {α : ℝ} (hα0 : α < 0) {N : ℕ} (hpos : ∀ k < N, 0 < w α k) :
    ∀ k, k + 1 < N → w α (k + 1) < w α k
  | 0, _ => by
    have h := w_column α 0
    have h0 := hpos 0 (by omega)
    simp only [ite_true, Nat.cast_zero] at h
    nlinarith
  | k + 1, hk => by
    have ih := w_succ_lt hα0 hpos k (by omega)
    have h := w_column α (k + 1)
    have h1 := hpos (k + 1) (by omega)
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at h
    push_cast at h
    nlinarith

theorem weight_lt_weight {N : ℕ} {α : ℝ} (hα : IsGreatest {x | (poly N).eval x = 0} α)
    {i j : Fin N} (hij : i < j) : weight N α j < weight N α i := by
  have hpos : ∀ k < N, 0 < w α k := fun k hk => weight_pos hα ⟨k, hk⟩
  have key : ∀ m k, k + m + 1 < N → w α (k + m + 1) < w α k := by
    intro m
    induction m with
    | zero => exact fun k hk => w_succ_lt (root_neg hα) hpos k hk
    | succ m ih =>
      intro k hk
      exact (w_succ_lt (root_neg hα) hpos (k + m + 1) (by omega)).trans (ih k (by omega))
  obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = i + m + 1 := ⟨j - i - 1, by omega⟩
  have := key m i (by omega)
  rw [← hm] at this
  exact this

theorem quasiStationary_eq_smul (N : ℕ) (α : ℝ) :
    quasiStationary N α = (∑ k, weight N α k)⁻¹ • weight N α := by
  funext j
  simp [quasiStationary, div_eq_inv_mul]

theorem quasiStationary_pos {N : ℕ} {α : ℝ} (hα : IsGreatest {x | (poly N).eval x = 0} α)
    (j : Fin N) : 0 < quasiStationary N α j :=
  div_pos (weight_pos hα j) (Finset.sum_pos (fun k _ => weight_pos hα k) ⟨j, Finset.mem_univ _⟩)

theorem sum_quasiStationary {N : ℕ} {α : ℝ} (hα : IsGreatest {x | (poly N).eval x = 0} α) :
    ∑ j, quasiStationary N α j = 1 := by
  obtain ⟨n, rfl, -, -⟩ := isGreatest_root_spec hα
  simp only [quasiStationary, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun k _ => weight_pos hα k) Finset.univ_nonempty).ne'

theorem quasiStationary_vecMul_transition {N : ℕ} {α : ℝ} (hα : (poly N).eval α = 0) (p : ℝ) :
    quasiStationary N α ᵥ* transition N p = (1 + p * α) • quasiStationary N α := by
  rw [quasiStationary_eq_smul, smul_vecMul, weight_vecMul_transition hα, smul_comm]

/-- **The quasi-stationary law decreases with the copy number.** If $\alpha$ is the largest real
root of $P_N$ and $v$ = `quasiStationary N α`, then $v_1 > v_2 > \dots > v_N$; in particular the
limiting copy-number law has mode $1$, for $N = 8$ and every other $N$. The proof uses
$\alpha < 0$ (`root_neg`) and the column equations of `weight_vecMul_generator`.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, "Limiting distributions in the basic model" (the modal number of copies is
$1$; Table 1 lists the law for $N = 8$), <https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem quasiStationary_lt {N : ℕ} {α : ℝ} (hα : IsGreatest {x | (poly N).eval x = 0} α)
    {i j : Fin N} (hij : i < j) : quasiStationary N α j < quasiStationary N α i :=
  div_lt_div_of_pos_right (weight_lt_weight hα hij)
    (Finset.sum_pos (fun k _ => weight_pos hα k) ⟨i, Finset.mem_univ _⟩)

/-- **Quasi-stationary copy-number law under chromosome missegregation.** Let $N \ge 1$ (forced by
the last hypothesis), $0 < p < 1/N$, and let $\alpha$ be the largest real root of $P_N$, where
$P_0 = 1$, $P_1 = X + 1$ and $P_n = (X + n) P_{n-1} - \frac{n(n-1)}{4} P_{n-2}$. With $J$ the
tridiagonal generator ($J_{cc} = -c$, $J_{c,c\pm1} = c/2$), $M = I + pJ$ the viable transition
matrix, $u_c = \frac{2^{c-1}}{c!} P_{c-1}(\alpha)$ and $v = u / \sum_c u_c$:

* $P_N = \det(XI - J)$, $\alpha$ is an eigenvalue of $J$, and every complex eigenvalue of $J$
  has real part at most $\alpha$;
* $v$ is a probability vector with positive entries, and $v M' = (1 + q\alpha) v$ for
  $M' = I + qJ$ and every real $q$;
* from every founder copy number $c$, the copy-number law among viable cells after $g$
  generations tends to $v$, which depends neither on $c$ nor on $p$;
* every complex eigenvalue of $M$ has absolute value at most $1 + p\alpha$;
* the expected number of viable cells grows asymptotically by the factor $2(1 + p\alpha)$ per
  generation for one chromosome type, and by $2(1 + p\alpha)^{23}$ for $23$ independent types;
* $v_1 > v_2 > \dots > v_N$, so the law has mode $1$;
* $P_8 = X^8 + 36X^7 + 504X^6 + 3528X^5 + 13230X^4 + 26460X^3 + 26460X^2 + 11340X + \frac{2835}{2}$.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447
(PMC6150543), Results, Lemma 1, Theorem 2, Lemma 3, Eqs. (2) and (3), Theorem 4 and the limiting
growth rate, and "Limiting distributions in the basic model",
<https://doi.org/10.1371/journal.pcbi.1006447>. -/
theorem quasiStationary_copyNumber_law {N : ℕ} {p α : ℝ} (hp : 0 < p) (hpN : p < 1 / N)
    (hα : IsGreatest {x | (poly N).eval x = 0} α) :
    (generator N).charpoly = poly N ∧
    (scalar (Fin N) α - generator N).det = 0 ∧
    (∀ μ : ℂ, (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (generator N).map Complex.ofReal).det = 0 →
      μ.re ≤ α) ∧
    (∀ j, 0 < quasiStationary N α j) ∧ ∑ j, quasiStationary N α j = 1 ∧
    (∀ q : ℝ, quasiStationary N α ᵥ* transition N q = (1 + q * α) • quasiStationary N α) ∧
    (∀ i j : Fin N, Tendsto (fun g => viableLaw N p i g j) atTop (𝓝 (quasiStationary N α j))) ∧
    (∀ μ : ℂ, (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (transition N p).map Complex.ofReal).det = 0 →
      ‖μ‖ ≤ 1 + p * α) ∧
    (∀ i : Fin N, Tendsto (fun g => viableCount N p i (g + 1) / viableCount N p i g) atTop
      (𝓝 (2 * (1 + p * α)))) ∧
    (∀ n : Fin 23 → Fin N, Tendsto (fun g => viableCountProd N p n (g + 1) /
      viableCountProd N p n g) atTop (𝓝 (2 * (1 + p * α) ^ 23))) ∧
    (∀ i j : Fin N, i < j → quasiStationary N α j < quasiStationary N α i) ∧
    poly 8 = X ^ 8 + 36 * X ^ 7 + 504 * X ^ 6 + 3528 * X ^ 5 + 13230 * X ^ 4 + 26460 * X ^ 3 +
      26460 * X ^ 2 + 11340 * X + C (2835 / 2) := by
  refine ⟨charpoly_generator N, by rw [det_scalar_sub_generator]; exact hα.1,
    re_le_of_det_generator_eq_zero hα, quasiStationary_pos hα, sum_quasiStationary hα,
    quasiStationary_vecMul_transition hα.1, tendsto_viableLaw hp hpN hα,
    norm_le_of_det_transition_eq_zero hp hpN hα, tendsto_viableCount_ratio hp hpN hα,
    fun n => ?_, fun i j hij => quasiStationary_lt hα hij, poly_eight⟩
  simpa using tendsto_viableCountProd_ratio hp hpN hα n

end Domains.Biology.CancerGenomics.ChromosomeMissegregation
