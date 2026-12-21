# Monotone and maximally monotone operators

A set-valued operator $A \colon H \rightrightarrows H$ on a real Hilbert space $H$ is monotone if $\langle u - v, x - y \rangle \ge 0$ for all $(x, u), (y, v) \in \operatorname{gra} A$, and maximally monotone if its graph cannot be properly enlarged while preserving monotonicity.

Let $H$ be a real Hilbert space and let $A \colon H \rightrightarrows H$ be a set-valued operator, identified with its graph $\operatorname{gra} A := \{(x, u) \in H \times H : u \in Ax\}$.

- $A$ is **monotone** if $\langle u - v, x - y \rangle \ge 0$ for all $(x, u), (y, v) \in \operatorname{gra} A$.
- For $\mu > 0$, $A$ is **$\mu$-strongly monotone** if $\langle u - v, x - y \rangle \ge \mu\|x - y\|^2$ for all $(x, u), (y, v) \in \operatorname{gra} A$.
- For $\beta > 0$, a single-valued operator $B \colon H \to H$ is **$\beta$-cocoercive** (inverse strongly monotone) if $\langle Bx - By, x - y \rangle \ge \beta\|Bx - By\|^2$ for all $x, y \in H$.
- $A$ is **maximally monotone** if $A$ is monotone and whenever $(x, u) \in H \times H$ satisfies $\langle u - v, x - y \rangle \ge 0$ for all $(y, v) \in \operatorname{gra} A$, one has $(x, u) \in \operatorname{gra} A$.

By Rockafellar's maximality theorem, the convex subdifferential $\partial f$ of every proper, lower semicontinuous, convex function $f \in \mathcal{F}_{0, \infty}(H)$ is maximally monotone. Nonzero skew-symmetric bounded linear operators $S^* = -S$ on $H$ provide fundamental examples of maximally monotone operators that are not subdifferentials of any convex function (arising in primal-dual saddle-point problems).

## Depends on

- [Convexity is monotonicity of the gradient](../../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/convex-iff-monotone-gradient.md)
- [Subdifferential of a convex function](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

- [Convexity is monotonicity of the gradient](../../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/convex-iff-monotone-gradient.md)
- [Subdifferential of a convex function](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Sources

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Definition 20.1, Definition 20.20, and Theorem 20.25, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone Operators*, Cambridge University Press, 2022, Chapter 2, [doi:10.1017/9781009160865](https://doi.org/10.1017/9781009160865).
