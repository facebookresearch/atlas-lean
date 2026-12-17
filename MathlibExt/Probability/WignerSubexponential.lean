/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance

/-!
# Wigner matrices with subexponential entry tails

This file defines the Wigner matrices of Bourgade, Lopatto and Zeitouni as a family indexed by
the size `N`: one random Hermitian `N × N` matrix for each `N`, real symmetric in the symmetry
class `β = 1` and complex Hermitian in the class `β = 2`. Its upper-triangular entries are
independent and centred, the off-diagonal entries have second moment `1 / N` and the diagonal
entries `C / N`, and the rescaled entries `√N H_ij` obey one subexponential tail bound for all
sizes and indices. In the complex class the real and imaginary parts of the upper-triangular
entries are independent as well, with variance `1 / (2N)` each off the diagonal.

## Main definitions

* `MathlibExt.Probability.IsSubexponentialWignerFamily β P H`: the random matrices `H N`, on the
  probability spaces `(Ω N, P N)`, form a Wigner family of symmetry class `β`.

## Implementation notes

* Both classes use complex matrices: the real symmetric class is the Hermitian matrices whose
  entries are all real, as for `wignerMatrix`.
* Each size `N` has its own probability space, and nothing links the matrices of different sizes;
  only the constants `C` and `c` are shared by all sizes.
* `wignerMatrix` and `wignerMatrixReal` read every size off one real array shared by all sizes,
  so they describe neither complex entries nor unrelated matrices of different sizes.

## References

* [P. Bourgade, P. Lopatto and O. Zeitouni, *Optimal rigidity and maximum of the characteristic
  polynomial of Wigner matrices* (§1.2, Definition 1.1 and (1.3))][bourgade2025optimal]
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory ProbabilityTheory

/-- **Wigner matrices with subexponential entry tails.** Let $\beta$ be a real number. For each
natural number $N$, $N = 0$ included (the empty matrix), let $\Omega_N$ be a measurable space
with a measure $P_N$, and let $H_N$ be a map from $\Omega_N$ to the complex $N \times N$
matrices, with rows and columns indexed by $\{0, \dots, N - 1\}$. For indices
$i, j \in \{0, \dots, N - 1\}$, write $H_{ij}$ for the complex function
$\omega \mapsto H_N(\omega)_{ij}$ on $\Omega_N$, $\operatorname{Re} H_{ij}$ and
$\operatorname{Im} H_{ij}$ for its real and imaginary parts, $\overline{z}$ for the complex
conjugate of a complex number $z$, and $\mathbb{E}$, $\operatorname{Var}$ and $\mathbb{P}$ for
expectation, variance and probability under $P_N$; $\mathbb{C}$ and $\mathbb{R}$ carry their
Borel $\sigma$-algebras. A real symmetric matrix is read as a complex Hermitian matrix whose
entries are all real. The family $(H_N)_{N \ge 0}$ is a Wigner family of symmetry class $\beta$
with subexponential entry tails when all of the following hold.

- $\beta = 1$ (the real symmetric class) or $\beta = 2$ (the complex Hermitian class).
- Every $P_N$ is a probability measure, and every $H_{ij}$ is measurable.
- For every $N$ and every $\omega \in \Omega_N$, the matrix $H_N(\omega)$ is Hermitian:
  $H_{ji}(\omega) = \overline{H_{ij}(\omega)}$ for all $i$ and $j$, $i = j$ included.
- If $\beta = 1$, the entry $H_{ij}(\omega)$ is real for every $N$, every $\omega \in \Omega_N$
  and all $i, j$.
- For every $N$, the entries $H_{ij}$ with $i \le j$ are mutually independent, and
  $\mathbb{E}[H_{ij}] = 0$ whenever $i \le j$.
- For every $N$, $\mathbb{E}|H_{ij}|^2 = 1/N$ whenever $i \ne j$.
- There is a real $C > 0$ such that $\mathbb{E}|H_{ii}|^2 = C/N$ for every $N$ and every $i$.
- If $\beta = 2$, then for every $N$ the real random variables $\operatorname{Re} H_{ij}$ and
  $\operatorname{Im} H_{ij}$, over all $i \le j$, are mutually independent, and both
  $\operatorname{Var}(\operatorname{Re} H_{ij})$ and $\operatorname{Var}(\operatorname{Im} H_{ij})$
  equal $1/(2N)$ whenever $i \ne j$.
- There is a real $c > 0$ such that
  $\mathbb{P}(|\sqrt{N}\, H_{ij}| > x) \le c^{-1} \exp(-x^c)$ for every $N$, all $i, j$ and
  every real $x > 0$.

Source: [P. Bourgade, P. Lopatto and O. Zeitouni, *Optimal rigidity and maximum of the
characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), published
open-access version (§1.2, Definition 1.1 and (1.3), pp. 163–164)][bourgade2025optimal]. The
upper-triangular indexing of the real and imaginary parts, and the value $1/(2N)$ of the two
variances, are derived here, after that definition. -/
structure IsSubexponentialWignerFamily (β : ℝ) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) : Prop where
  /-- The symmetry class is $1$ (real symmetric) or $2$ (complex Hermitian). -/
  beta_eq_one_or_two : β = 1 ∨ β = 2
  /-- Every $P_N$ is a probability measure. -/
  isProbabilityMeasure : ∀ N, IsProbabilityMeasure (P N)
  /-- Every entry is a random variable. -/
  measurable : ∀ N (i j : Fin N), Measurable fun ω ↦ H N ω i j
  /-- Every sample is a Hermitian matrix. -/
  isHermitian : ∀ N ω, (H N ω).IsHermitian
  /-- In the real symmetric class every entry is real. -/
  im_eq_zero_of_beta_eq_one : β = 1 → ∀ N ω (i j : Fin N), (H N ω i j).im = 0
  /-- The upper-triangular entries are independent. -/
  iIndepFun_upper : ∀ N,
    iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ fun ω ↦ H N ω p.1.1 p.1.2) (P N)
  /-- The upper-triangular entries are centred. -/
  integral_eq_zero_of_le : ∀ N (i j : Fin N), i ≤ j → ∫ ω, H N ω i j ∂P N = 0
  /-- The off-diagonal entries have second moment $1/N$. -/
  integral_norm_sq_of_ne : ∀ N (i j : Fin N), i ≠ j → ∫ ω, ‖H N ω i j‖ ^ 2 ∂P N = (N : ℝ)⁻¹
  /-- The diagonal entries have second moment $C/N$, for one $C > 0$ and all sizes. -/
  exists_integral_norm_sq_diag :
    ∃ C : ℝ, 0 < C ∧ ∀ N (i : Fin N), ∫ ω, ‖H N ω i i‖ ^ 2 ∂P N = C / N
  /-- In the complex Hermitian class, the real and imaginary parts of the upper-triangular
  entries are all independent. -/
  iIndepFun_re_im : β = 2 → ∀ N,
    iIndepFun (Sum.elim
      (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ fun ω ↦ (H N ω p.1.1 p.1.2).re)
      (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ fun ω ↦ (H N ω p.1.1 p.1.2).im)) (P N)
  /-- In the complex Hermitian class, the real part of an off-diagonal entry has variance
  $1/(2N)$. -/
  variance_re_of_ne : β = 2 → ∀ N (i j : Fin N), i ≠ j →
    variance (fun ω ↦ (H N ω i j).re) (P N) = (2 * N : ℝ)⁻¹
  /-- In the complex Hermitian class, the imaginary part of an off-diagonal entry has variance
  $1/(2N)$. -/
  variance_im_of_ne : β = 2 → ∀ N (i j : Fin N), i ≠ j →
    variance (fun ω ↦ (H N ω i j).im) (P N) = (2 * N : ℝ)⁻¹
  /-- The rescaled entries $\sqrt{N} H_{ij}$ have one subexponential tail bound, for one $c > 0$
  and all sizes and indices. -/
  exists_tail_le : ∃ c : ℝ, 0 < c ∧ ∀ N (i j : Fin N) (x : ℝ), 0 < x →
    (P N).real {ω | x < √(N : ℝ) * ‖H N ω i j‖} ≤ c⁻¹ * Real.exp (-(x ^ c))

end MathlibExt.Probability
