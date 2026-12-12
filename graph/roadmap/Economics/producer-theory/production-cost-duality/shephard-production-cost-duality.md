# Shephard's Production–Cost Duality Theorem

Shephard's duality theorem states that a regular technology and its cost function carry the same information: the technology can be recovered from its cost function, and the functions that are cost functions of regular technologies are characterized by monotonicity, homogeneity and concavity in input prices. It also identifies the cost-minimizing input vectors with the supergradients of the cost function (Shephard's lemma).

## Statement

Let $L$ be a regular input requirement correspondence on $Y$ with cost function $C$ and cost correspondence $X^{\circ}$, as in [Regular Input Requirement Sets and the Cost Correspondence](input-requirement-and-cost-correspondence.md).

1. (Properties.) For each $y \in Y$, the function $C(y, \cdot)$ on $\mathbb{R}^n_{++}$ is nonnegative, nondecreasing, positively homogeneous of degree one and concave, hence continuous; for each $w$, the function $C(\cdot, w)$ is nondecreasing on $Y$.
2. (Recovery.) For each $y \in Y$,

    $$L(y) = \lbrace x \in \mathbb{R}^n_{+} : w \cdot x \ge C(y, w) \text{ for all } w \in \mathbb{R}^n_{++} \rbrace.$$

3. (Converse.) Let $c : Y \times \mathbb{R}^n_{++} \to [0, \infty)$ be such that each $c(y, \cdot)$ is nondecreasing, positively homogeneous of degree one and concave, and each $c(\cdot, w)$ is nondecreasing on $Y$. Then

    $$L^{c}(y) = \lbrace x \in \mathbb{R}^n_{+} : w \cdot x \ge c(y, w) \text{ for all } w \in \mathbb{R}^n_{++} \rbrace$$

    defines a regular input requirement correspondence on $Y$ whose cost function is $c$, and $L^{c}$ is the only regular input requirement correspondence with cost function $c$.

4. (Shephard's lemma.) For $y \in Y$ and $w \in \mathbb{R}^n_{++}$, the set $X^{\circ}(y, w)$ is the superdifferential of $C(y, \cdot)$ at $w$; in particular, if $C(y, \cdot)$ is differentiable at $w$, then $X^{\circ}(y, w) = \lbrace \nabla_w C(y, w) \rbrace$.

## Depends on

- [Regular Input Requirement Sets and the Cost Correspondence](input-requirement-and-cost-correspondence.md)
- [Cost function](../cost-function/cost-fn.md)

## Proof depends on

- [Regular Input Requirement Sets and the Cost Correspondence](input-requirement-and-cost-correspondence.md)
- [Hahn–Banach extension of a linear functional dominated by a sublinear functional](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Expansion

A proof must establish the following steps.

1. (Properties.) $C(y, \cdot)$ is a pointwise minimum of the linear functions $w \mapsto w \cdot x$ over $x \in L(y) \subseteq \mathbb{R}^n_{+}$, which gives nonnegativity, monotonicity, homogeneity and concavity; nestedness of $L$ gives monotonicity in $y$.
2. (Recovery.) The inclusion of $L(y)$ in the right-hand side is immediate. Conversely, a point $x \in \mathbb{R}^n_{+}$ outside the closed convex set $L(y)$ is strictly separated from it by some $w$ (Hahn–Banach separation); free disposal forces $w \ge 0$, and replacing $w$ by $w + \varepsilon (1, \dots, 1)$ for small $\varepsilon > 0$ keeps the separation strict and gives $w \cdot x < C(y, w)$ for some $w \in \mathbb{R}^n_{++}$.
3. (Converse.) A finite concave function on the open set $\mathbb{R}^n_{++}$ has a nonempty superdifferential at every point: its hypograph is convex with nonempty interior, the Hahn–Banach theorem gives a supporting hyperplane at $(w, c(y, w))$, and this hyperplane is not vertical because $w$ is an interior point of the domain. For a supergradient $x$ of $c(y, \cdot)$ at $w$, monotonicity gives $x \ge 0$ and homogeneity gives $w \cdot x = c(y, w)$ and $w' \cdot x \ge c(y, w')$ for all $w'$; hence $x \in L^{c}(y)$ attains the value $c(y, w)$. Closedness, convexity and free disposal of $L^{c}(y)$ are immediate, nestedness follows from monotonicity of $c$ in $y$, and uniqueness follows from the recovery formula of part 2.
4. (Shephard's lemma.) The superdifferential at $w$ of the support function $C(y, \cdot)$ of the closed convex set $L(y)$ is the set of points of $L(y)$ at which $w \cdot x$ attains its minimum.

## Sources

- Ronald W. Shephard, *Theory of Cost and Production Functions*, Princeton University Press, 1970.
- W. E. Diewert, "Duality approaches to microeconomic theory", in *Handbook of Mathematical Economics*, Vol. 2, Ch. 12, pp. 535–599, 1982, [doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4).
