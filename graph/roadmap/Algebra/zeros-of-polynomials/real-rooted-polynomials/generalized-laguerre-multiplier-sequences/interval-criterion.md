# An interval criterion for generalized Laguerre multipliers

Fix a real number $\alpha>-1$. For $n\ge0$ use the Laguerre basis of $\mathbb R[x]$ with normalization

$$
L_n^{(\alpha)}(x)=\sum_{j=0}^n\binom{n+\alpha}{n-j}\frac{(-x)^j}{j!}.
$$

For a real upper argument $u$ and an integer $j\ge0$, $\binom{u}{j}=\prod_{i=0}^{j-1}(u-i)/j!$, with empty product $1$. Let $(a_k)_{k\ge0}$ be real and set

$$
\lambda_n=\sum_{k=0}^n\binom nk a_k,\qquad
p(y)=\sum_{k\ge0}\binom{k+\alpha}{k}a_k y^k\in\mathbb R[[y]].
$$

Assume that there is no integer $j\ge0$ for which $\lambda_n=0$ at every index outside $\{j,j+1\}$. Let $T$ be the real-linear operator determined by $T(L_n^{(\alpha)})=\lambda_n L_n^{(\alpha)}$ at each index.

Then $T$ preserves real-rootedness **if and only if** $p(y)$ is a polynomial and every complex zero of $p$ belongs to the closed interval $[-1,0]$. Preservation means that an input with only real zeros gives an output with only real zeros or the zero polynomial; constants are allowed. Finiteness of the series is part of the criterion.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) gives $\mathbb R[x]$, and [Linear map](../../../modules/linear-map.md) gives the operator specified on the basis in (1.1).
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md) gives the ordinary weights $\binom nk$, while the [Generalized binomial coefficient of complex arguments](../../../../Combinatorics/binomial-coefficients/binomial-sums/knuth-s-old-sum/gamma-binom.md) agrees with the displayed product for the real upper and natural lower arguments occurring here.
- [Real-rooted polynomials](../is-real-rooted.md) tests zeros after viewing the real polynomial over $\mathbb C$; $p$ itself starts as a formal series, with no convergence assumption.

## Proof depends on

- Borcea–Brändén's symbol criterion (Theorem 2.1 in the cited version), Lemmas 2.2 and 2.4, and Corollary 2.3 reduce the nontrivial diagonal case to a test on the symbol expressed through $p$ and its derivatives.
- For necessity, §2.1 uses Hermite–Biehler (Theorem 2.5), interlacing and a [Wronskian of a finite family of polynomials](../../../polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/polynomial-wronskian.md), with the paper's convention $W[f,g]=f'g-fg'$ (the negative of the linked two-polynomial determinant).
- For sufficiency, §2.2 uses the factors $y+\theta$ with $0\le\theta\le1$, [Stable polynomials](../../stable-polynomials/is-stable.md) in two variables, and Laguerre's nonnegative multiplier sequence with entries $1/\prod_{i=1}^k(\alpha+i)$.

## Expansion

Formalize the equivalence in Brändén–Ottergren, Theorem 1.1, with its nontrivial-support hypothesis.

## Sources

- Petter Brändén and Elin Ottergren, [*A characterization of multiplier sequences for generalized Laguerre bases*](https://doi.org/10.1007/s00365-013-9204-4), *Constructive Approximation* **39** (2014), no. 3, 585–596. Locators for [arXiv:1210.7151v2](https://arxiv.org/abs/1210.7151v2): diagonal action and (1.1), p. 1; support convention, pp. 1–2; Theorem 1.1 and Remark 1.3, p. 2; proof in §2, pp. 2–7.
- Mathlib, [PowerSeries](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L56 "PowerSeries"), for the formal one-variable series ring.
