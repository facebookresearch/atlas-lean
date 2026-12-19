# The symbol as a series of shifted Laguerre polynomials

Let $\alpha>-1$ be real, let $(\lambda_n)_{n\ge0}$ be any real sequence and let $T=T_{\alpha,\lambda}$ be the Laguerre diagonal operator. Put

$$
a_k=\sum_{j=0}^k(-1)^{k-j}\binom kj\lambda_j\qquad(k\ge0).
$$

In $\mathbb R[x][[y]]$ the symbol satisfies

$$
G_T(x,y)=e^{-xy}\sum_{k\ge0}a_k y^k L_k^{(\alpha)}(x(1+y)),
$$

where $e^{-xy}=\sum_{j\ge0}(-xy)^j/j!$.

## Depends on

- [Diagonal action in the generalized Laguerre basis](laguerre-diagonal-operator.md)
- [The transcendental symbol of a polynomial operator](transcendental-symbol.md)
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md)

## Proof depends on

- [Binomial inversion](../../../../Combinatorics/stirling-bell-eulerian/bernoulli-euler-genocchi/carlitz-q-bernoulli-polynomials/binomial-inversion-iff.md)
- [Generalized binomial coefficient of complex arguments](../../../../Combinatorics/binomial-coefficients/binomial-sums/knuth-s-old-sum/gamma-binom.md)

## Expansion

Separate the generating function of the Laguerre basis and its binomially weighted version for a fixed $k$ in the proof of Lemma 2.2. Record the formal substitution $t=y/(1+y)$ and the action of the basis multiplier with eigenvalues $\binom nk$.

## Sources

- Petter Brändén and Elin Ottergren, [*A characterization of multiplier sequences for generalized Laguerre bases*](https://arxiv.org/pdf/1210.7151v2), arXiv:1210.7151v2 (20 April 2013), Remark 1.3, p. 2, and Lemma 2.2 and proof, pp. 3–4. The [arXiv listing](https://arxiv.org/abs/1210.7151v2) (read 19 December 2026) identifies this revision as accepted for *Constructive Approximation*. Journal edition: [*Constructive Approximation* **39** (2014), no. 3, 585–596](https://doi.org/10.1007/s00365-013-9204-4) (not read; unverified).
