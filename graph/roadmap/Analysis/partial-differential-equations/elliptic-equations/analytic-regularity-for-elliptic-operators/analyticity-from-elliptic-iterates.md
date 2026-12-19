# Analyticity from elliptic iterates

Let $\Omega\subseteq\mathbb R^n$ be open and let $A$ be a linear elliptic differential operator of positive order $m$ with analytic coefficients on $\Omega$. Let $u\in C^\infty(\Omega)$ and suppose there is a single constant $c>0$ such that

$$
\|A^k u\|_{L^2(\Omega)}\le (km)!\,c^{k+1}\qquad(k=0,1,2,\ldots).
$$

Here $A^k$ means iteration, with $A^0u=u$, and the norm is for Lebesgue measure. Then $u$ is real analytic on $\Omega$. The coefficients and the function may be complex valued.

## Depends on

- [Ellipticity of a scalar differential operator](ellipticity-of-a-scalar-differential-operator.md): in Euclidean coordinates.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness means differentiability of every order on the open set.
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): for complex values use the real and imaginary parts.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $p=2$ on $\Omega$ for every iterate, including $u$ itself.

## Proof depends on

- Interior elliptic estimates on nested balls, interpolation between derivative orders, and factorial bounds for commutators with analytic coefficients.
- Local Sobolev estimates converting bounds on square integrals of derivatives into pointwise bounds.
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): the one-variable remainder on a line segment, separately for real and imaginary parts.

## Expansion

Separate the interior estimate and the interpolation inequality in Lemmas 3.2 and 3.3 from the commutator estimate in Lemma 4.1. Attach the induction on derivative orders in Lemmas 4.2–4.4, then the passage from (4.24) to (4.27) on a smaller ball and the local Sobolev step. Keep the constants uniform in the iterate number.

## Sources

- Takeshi Kotake and Mudumbai S. Narasimhan, *Regularity theorems for fractional powers of a linear elliptic operator*, Bulletin de la Société Mathématique de France 90 (1962), 449–471, [§2, Theorem 1 and the preceding operator convention, pp. 450–451](https://www.numdam.org/item/BSMF_1962__90__449_0.pdf#page=3). The proof uses [§3, Lemmas 3.2–3.3, pp. 453–454](https://www.numdam.org/item/BSMF_1962__90__449_0.pdf#page=6), [§4, Lemmas 4.1–4.4, pp. 455–459](https://www.numdam.org/item/BSMF_1962__90__449_0.pdf#page=8), and [the proof of Theorem 1, (4.24)–(4.27), p. 460](https://www.numdam.org/item/BSMF_1962__90__449_0.pdf#page=13).
