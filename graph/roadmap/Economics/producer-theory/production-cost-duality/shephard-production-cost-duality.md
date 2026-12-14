# Shephard's production–cost duality theorem

Let $L$ be a regular input requirement correspondence on $Y$ with cost function $C$ and cost correspondence $X^{\circ}$, as in [Regular input requirement sets and the cost correspondence](input-requirement-and-cost-correspondence.md).

1. (Properties.) For each $y \in Y$, the function $C(y, \cdot)$ on $\mathbb{R}^n_{++}$ is nonnegative, nondecreasing and continuous; for each $w \in \mathbb{R}^n_{++}$, the function $C(\cdot, w)$ is nondecreasing on $Y$.
2. (Recovery.) For each $y \in Y$,

    $$L(y) = \lbrace x \in \mathbb{R}^n_{+} : w \cdot x \ge C(y, w) \text{ for all } w \in \mathbb{R}^n_{++} \rbrace.$$

3. (Converse.) Let $c : Y \times \mathbb{R}^n_{++} \to [0, \infty)$ be such that each $c(y, \cdot)$ is nondecreasing, positively homogeneous of degree one and concave, and each $c(\cdot, w)$ is nondecreasing on $Y$. Then

    $$L^{c}(y) = \lbrace x \in \mathbb{R}^n_{+} : w \cdot x \ge c(y, w) \text{ for all } w \in \mathbb{R}^n_{++} \rbrace$$

    defines a regular input requirement correspondence on $Y$ whose cost function is $c$, and $L^{c}$ is the only regular input requirement correspondence with cost function $c$.

4. (Shephard's lemma.) For $y \in Y$ and $w \in \mathbb{R}^n_{++}$, the set $X^{\circ}(y, w)$ is the superdifferential of $C(y, \cdot)$ at $w$; in particular, if $C(y, \cdot)$ is differentiable at $w$, then $X^{\circ}(y, w) = \lbrace \nabla_w C(y, w) \rbrace$.

## Remarks

The technology and its cost function carry the same information: the technology can be recovered from its cost function, and the cost functions of regular technologies are exactly the functions that are nonnegative and nondecreasing in output as well as nondecreasing, homogeneous of degree one and concave in input prices. For fixed $y$, the function $C(y, \cdot)$ is the cost function $w \mapsto \inf \lbrace w \cdot x : x \in V \rbrace$ of the nonempty set $V = L(y) \subseteq \mathbb{R}^n_{+}$, so its concavity and degree-one homogeneity are [The cost function is concave on nonnegative prices](../cost-function/concave-on-cost-fn-nonneg.md) and [The cost function is homogeneous of degree one](../cost-function/cost-fn-smul.md); part 1 records the remaining properties.

## Depends on

- [Regular input requirement sets and the cost correspondence](input-requirement-and-cost-correspondence.md)
- [Cost function](../cost-function/cost-fn.md)

## Proof depends on

- [The cost function is concave on nonnegative prices](../cost-function/concave-on-cost-fn-nonneg.md)
- [The cost function is homogeneous of degree one](../cost-function/cost-fn-smul.md)
- [Strict separation of a point from a closed convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)
- [Shephard's lemma in infimum form](../../consumer-theory/shephard-s-lemma/has-fderiv-at-expenditure-eq-hicksian-de.md)

## Expansion

A good expansion replaces this page by four planned pages: properties (part 1), recovery (part 2), characterization of cost functions (part 3) and Shephard's lemma for the cost correspondence (part 4). A proof must establish the following steps.

1. (Properties.) $C(y, \cdot)$ is a pointwise minimum of the linear functions $w \mapsto w \cdot x$ over $x \in L(y) \subseteq \mathbb{R}^n_{+}$, which gives nonnegativity and monotonicity in $w$; nestedness of $L$ gives monotonicity in $y$. [The cost function is concave on nonnegative prices](../cost-function/concave-on-cost-fn-nonneg.md) makes $C(y, \cdot)$ continuous on the open set $\mathbb{R}^n_{++}$.
2. (Recovery.) The inclusion of $L(y)$ in the right-hand side is immediate. Conversely, a point $x \in \mathbb{R}^n_{+}$ outside the closed convex set $L(y)$ is strictly separated from it by some $w$; free disposal forces $w \ge 0$, and replacing $w$ by $w + \varepsilon (1, \dots, 1)$ for small $\varepsilon > 0$ keeps the separation strict and gives $w \cdot x < C(y, w)$ for some $w \in \mathbb{R}^n_{++}$.
3. (Converse.) A finite concave function on the open set $\mathbb{R}^n_{++}$ has a nonempty superdifferential at every point: its hypograph is convex with nonempty interior, the Hahn–Banach theorem gives a supporting hyperplane at $(w, c(y, w))$, and this hyperplane is not vertical because $w$ is an interior point of the domain. For a supergradient $x$ of $c(y, \cdot)$ at $w$, monotonicity gives $x \ge 0$ and homogeneity gives $w \cdot x = c(y, w)$ and $w' \cdot x \ge c(y, w')$ for all $w'$; hence $x \in L^{c}(y)$ attains the value $c(y, w)$. Closedness, convexity and free disposal of $L^{c}(y)$ are immediate, nestedness follows from monotonicity of $c$ in $y$, and uniqueness follows from the recovery formula of part 2.
4. (Shephard's lemma.) By homogeneity of degree one, the superdifferential at $w$ of the support function $C(y, \cdot)$ of the closed convex set $L(y)$ is the set of points of $L(y)$ at which $w \cdot x$ attains its minimum; when $C(y, \cdot)$ is differentiable at $w$, [Shephard's lemma in infimum form](../../consumer-theory/shephard-s-lemma/has-fderiv-at-expenditure-eq-hicksian-de.md) (with constraint set $X = L(y)$) gives $X^{\circ}(y, w) = \lbrace \nabla_w C(y, w) \rbrace$.

## Sources

- Ronald W. Shephard, *Theory of Cost and Production Functions*, Princeton University Press, 1970, Ch. 4 (the factor minimal cost function, pp. 79–95) and Ch. 8 (duality of cost and production structures, pp. 159–177).
- W. E. Diewert, "Duality approaches to microeconomic theory", Ch. 12 of *Handbook of Mathematical Economics*, Vol. 2, 1982, pp. 535–599, [doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4), pp. 537–545 (duality between cost and production functions).
- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Section 5.C, Proposition 5.C.2 (pp. 140–141): properties (i) and (ii), the recovery formula (iii) and Shephard's lemma (vi), for a single output.
