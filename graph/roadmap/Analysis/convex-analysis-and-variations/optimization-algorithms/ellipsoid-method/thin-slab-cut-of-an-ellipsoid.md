# Volume of an ellipsoid cut to a thin slab away from one of its points

Let $D\ge1$, let $E\subset\mathbb R^D$ be an [ellipsoid](ellipsoid.md) with any centre, let $\ell\colon\mathbb R^D\to\mathbb R$ be an affine function, let $\kappa>0$, and suppose that $\ell(u)\ge\kappa$ for some $u\in E$. Then the set

$$
\Bigl\{x\in E:|\ell(x)|\le\frac{\kappa}{3\sqrt D}\Bigr\}
$$

is contained in an ellipsoid $E'$ with $\operatorname{vol}E'\le\frac35\operatorname{vol}E$.

The hyperplane $\ell=0$ need not pass through the centre of $E$.

## Depends on

- [Ellipsoid with centre $a$ and matrix $A$](ellipsoid.md)

## Proof depends on

- [Volume of an ellipsoid](volume-ellipsoid.md)

## Expansion

A good expansion first reduces to the unit ball by an affine map, and treats $D=1$ separately. For $D\ge2$ the ellipsoid $E'$ comes from a sum of the two inequalities that define the ball and the slab.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", AISTATS 2020, PMLR 108:2010–2020, in the numbering of arXiv:1910.10597v1, Appendix A, Lemma A.6 (not read; unverified), for a volume reduction of this kind for minimum-volume enclosing ellipsoids.
- The statement in this form and its proof are derived here.
