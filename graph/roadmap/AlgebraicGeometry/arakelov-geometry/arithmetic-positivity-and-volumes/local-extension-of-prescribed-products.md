# Local extension of prescribed products of sections

Work over one field $K_0$ at a time: $\mathbb R$, $\mathbb C$ or a complete discretely valued field.
Let $K$ be an algebraic closure and $K_s$ the separable closure in $K$. Let $X_0$ be projective over $K_0$,
$Y_0\subset X_0$ a closed subvariety over $K_0$, and $X,Y$ their base changes to $K$.
Let $L$ be an ample line bundle on $X_0$ with a semiample metric over $X(K)$ invariant under
$\operatorname{Gal}(K_s/K_0)$. Let $M$ be a coherent sheaf on $X_0$ with $M|_{Y_0}$ torsion free.
Give $M$ and $M|_{Y_0}$ bounded invariant metrics in the sense of Zhang's (a.3).

Fix sections $s_i\in H^0(Y_0,L|_{Y_0})$ for $1\le i\le r$ and $m\in H^0(Y_0,M|_{Y_0})$.
For every $\varepsilon>0$ and all nonnegative multi-indices $\alpha$ with $k=\sum_i\alpha_i$ sufficiently large,
there is a section $u\in H^0(X_0,L^{\otimes k}\otimes M)$ over $K_0$ satisfying

$$u|_Y=m\prod_i s_i^{\alpha_i},\qquad
\|u\|_{\sup,X}\le e^{\varepsilon k}\|m\|_{\sup,Y}\prod_i\|s_i\|_{\sup,Y}^{\alpha_i}.$$

The suprema are over geometric points. This concerns products of fixed sections, not arbitrary sections with the
loss measured against their own norm. It does not give one rational lift controlling all places simultaneously.

## Depends on

- [Semiample metric on an ample line bundle](semiample-metric-on-an-ample-line-bundle.md)
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Is Ample Line](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)

## Proof depends on

- [Lifting products of sections in positive curvature](lifting-products-in-positive-curvature.md)

## Expansion

Define the bounded metrics on coherent sheaves using the projectivization in (a.3). Separate the reductions
(A)–(D) from the projective-space case (3.4). Link the archimedean approximation and descent and the finite-place
model, restriction and descent arguments.

## Sources

- Shouwu Zhang, [*Positive Line Bundles on Arithmetic Varieties*](https://web.math.princeton.edu/~shouwu/publications/plav.pdf), *Journal of the American Mathematical Society* **8** (1995), 187–221, (3.2) and Theorem (3.3), pp. 197–198; proof and Lemma (3.4), pp. 198–200; Appendix (a.3), p. 219.
