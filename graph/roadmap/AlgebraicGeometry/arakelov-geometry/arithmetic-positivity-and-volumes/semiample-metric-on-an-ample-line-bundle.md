# Semiample metric on an ample line bundle

Let $X$ be a projective variety over an algebraically closed valued field $K$ as in Zhang's Appendix (a.1):
$K=\mathbb C$ or a nonarchimedean algebraic extension of a complete discretely valued subfield as specified there.
Let $L$ be ample with a continuous bounded metric. Write $\|s\|_{\sup}$ for the supremum of the pointwise norms
of a section over $X(K)$, using the induced metric on a tensor power.

In the section formulation, the metric is **semiample** if for every $\varepsilon>0$ there is an integer $n>0$
such that for each $x\in X(K)$ some nonzero $s\in H^0(X,L^{\otimes n})$ satisfies

$$\|s\|_{\sup}\le e^{n\varepsilon}\|s(x)\|.$$

The exponent is common to all points; the section may depend on the point.

## Depends on

- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Is Ample Line](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

None; this is a definition.

## Expansion

Specify the bounded class of metrics and the quotient metrics of evaluation on high powers. Relate the section
formulation to the uniform comparison of their roots with the original metric in (3.1).

## Sources

- Shouwu Zhang, [*Positive Line Bundles on Arithmetic Varieties*](https://web.math.princeton.edu/~shouwu/publications/plav.pdf), *Journal of the American Mathematical Society* **8** (1995), 187–221, (3.1), p. 197, section formulation; Appendix (a.1)–(a.2), pp. 218–219.
