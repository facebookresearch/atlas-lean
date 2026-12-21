# Integrability thresholds for an inverse radial power

Fix $n\ge2$, a real exponent $1\le p<n$, and $\alpha>0$. Let $B$ be the open unit ball about the origin in $\mathbb R^n$, and let $u(x)=\lVert x\rVert^{-\alpha}$ for $x\in B\setminus\{0\}$. Up to values on the null set $\{0\}$, the two membership tests for Lebesgue volume are

$$
\begin{aligned}
u\in L^p(B) &\quad\Longleftrightarrow\quad \alpha p<n,\\
u\in W^{1,p}(B) &\quad\Longleftrightarrow\quad (\alpha+1)p<n.
\end{aligned}
$$

The second space requires both the function and its first weak partial derivatives to belong to $L^p(B)$.

## Depends on

- [Real $n$-space with the Euclidean norm](../rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)

## Proof depends on

- [Weak gradient of an inverse radial power](weak-gradient-of-an-inverse-radial-power.md)

## Expansion

Attach radial integration on the unit ball and the power-integral test at zero used for the two thresholds in Kinnunen, §1.2, Example 1.10, p. 7.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, pp. 6–7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=9) (radial differentiation and both strict tests on p. 7, before the translated sum); [Definition 1.8 and Remark 1.9(1), pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7) (Sobolev membership and almost-everywhere convention).
