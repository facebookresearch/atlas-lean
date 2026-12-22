# Resolvent and Cayley operator of a maximally monotone operator

For a maximally monotone operator $A \colon H \rightrightarrows H$ and $\gamma > 0$, the resolvent $J_{\gamma A} = (I + \gamma A)^{-1}$ and reflected resolvent (Cayley operator) $R_{\gamma A} = 2 J_{\gamma A} - I$ are single-valued maps with full domain $H$.

Let $H$ be a real Hilbert space, let $A \colon H \rightrightarrows H$ be maximally monotone, and let $\gamma > 0$. By Minty's surjectivity theorem, for every $z \in H$ there is a unique pair $(x, u) \in \operatorname{gra} A$ such that $x + \gamma u = z$. The **resolvent** $J_{\gamma A} \colon H \to H$ and **reflected resolvent** (or **Cayley operator**) $R_{\gamma A} \colon H \to H$ are defined by

$$
J_{\gamma A}(z) := (I + \gamma A)^{-1}(z) = x, \qquad R_{\gamma A}(z) := 2 J_{\gamma A}(z) - z = x - \gamma u.
$$

Thus $x = J_{\gamma A}(z)$ holds if and only if $\frac{1}{\gamma}(z - x) \in Ax$, and $0 \in Ax$ holds if and only if $J_{\gamma A}(x) = x$ (equivalently $R_{\gamma A}(x) = x$). When $A = \partial f$ for a proper, lower semicontinuous, convex function $f \in \mathcal{F}_{0, \infty}(H)$, the optimality condition $\frac{1}{\gamma}(z - x) \in \partial f(x)$ identifies the resolvent with the proximal map: $J_{\gamma \partial f} = \operatorname{prox}_{\gamma f}$.

## Depends on

- [Monotone and maximally monotone operators](monotone-and-maximally-monotone-operators.md)
- [Minty's surjectivity theorem](minty-surjectivity-theorem.md)
- [The proximal map of a lower semicontinuous convex function](../../../projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)

## Proof depends on

- [Minty's surjectivity theorem](minty-surjectivity-theorem.md)
- [The proximal map of a lower semicontinuous convex function](../../../projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)

## Sources

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Definition 23.1 and Proposition 23.8, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone Operators*, Cambridge University Press, 2022, Section 2.2, [doi:10.1017/9781009160865](https://doi.org/10.1017/9781009160865).
