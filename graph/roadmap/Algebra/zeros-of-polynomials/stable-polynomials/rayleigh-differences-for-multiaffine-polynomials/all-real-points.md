# The Rayleigh difference criterion for real stability

Let $f\in\mathbb R[z_1,\ldots,z_n]$ be a **nonzero** polynomial of degree at most one in each variable. It is real stable, meaning $f(w_1,\ldots,w_n)\ne0$ whenever every $w_k$ lies in the open upper half-plane, if and only if

$$\Delta_{ij}(f)(x)\ge0\qquad\text{for every }x\in\mathbb R^n\text{ and all }1\le i,j\le n,$$

where $\Delta_{ij}(f)=(\partial_i f)(\partial_j f)-f\,\partial_i\partial_j f$. The tests are at all real points, not just points with positive coordinates, and equality is allowed. There is no sign assumption on the coefficients.

## Depends on

- [Real stable polynomials](../is-real-stable.md)
- [Rayleigh difference of a polynomial](rayleigh-difference.md)

## Proof depends on

- [Rayleigh differences after separating one variable](rayleigh-difference-in-the-remaining-variables.md)
- Corollary 5.5 (v4, p. 9) tests stability of $h+z_n g$ by stability of all nonzero real combinations of $h,g$ and the signs of $g\,\partial_j h-h\,\partial_j g$. In the reverse implication of Theorem 5.6, Brändén uses induction on the number of variables and real specializations of $z_n$ to verify the conditions of that corollary (v4, p. 10).

## Expansion

Formalize the two implications of Brändén’s Theorem 5.6 for a nonzero real multiaffine polynomial (v4, pp. 9–10).

## Related results

- [Stable polynomials](../is-stable.md)
- [Real-rootedness of univariate specializations of real stable polynomials](../is-real-rooted-univariate-specialization.md)
- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](https://github.com/facebookresearch/atlas-lean/blob/b8c9cc5f768473de1749e3df0ab8ddacccbb717a/graph/roadmap/Probability/point-processes/determinantal-and-rayleigh-laws/binary-law-generating-models.md)
- [Stability of block-count generating polynomials](https://github.com/facebookresearch/atlas-lean/blob/b8c9cc5f768473de1749e3df0ab8ddacccbb717a/MathlibExt/Probability/PointProcess/BinaryCylinderLaw.lean#L371)

## Sources

- Petter Brändén, [*Polynomials with the half-plane property and matroid theory*](https://doi.org/10.1016/j.aim.2007.05.011), *Advances in Mathematics* 216 (2007). Locators refer to [arXiv:math/0605678v4](https://arxiv.org/abs/math/0605678v4), the version read: §5, Corollary 5.5, p. 9, and Theorem 5.6 with its proof, pp. 9–10.
