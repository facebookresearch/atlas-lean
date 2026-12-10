# Signed sets, composition, and signed orthogonality

A signed set on a ground set $E$ assigns each element a sign in $\{+, -, 0\}$, carrying the conformal partial order, the associative non-commutative composition operation, and the signed orthogonality relation $X \perp Y$ fundamental to oriented matroid duality.

Let $E$ be a set (finite or infinite). A **signed set** (or **sign vector**) on $E$ is a map $X \colon E \to \{+, -, 0\}$, equivalently an ordered pair $X = (X^+, X^-)$ of disjoint subsets of $E$ with $X^+ = X^{-1}(+)$ and $X^- = X^{-1}(-)$. Its **support** is $\underline{X} = X^+ \cup X^-$, its **zero set** is $z(X) = E \setminus \underline{X}$, its **opposite** is $-X = (X^-, X^+)$, and the **zero sign vector** $0$ has $\underline{0} = \emptyset$. A signed set $X$ is **positive** (written $X \ge 0$) if $X^- = \emptyset$, and **strictly positive** if $X^+ = E$.

For signed sets $X, Y \in \{+, -, 0\}^E$:

- **Separation set:** the subset of elements on which $X$ and $Y$ carry opposite nonzero signs is

    $$
    S(X, Y) = (X^+ \cap Y^-) \cup (X^- \cap Y^+) = \{e \in E : X(e) = -Y(e) \neq 0\}.
    $$

- **Conformal partial order:** $X \le Y$ (read "$X$ conforms to $Y$") holds if $X^+ \subseteq Y^+$ and $X^- \subseteq Y^-$, equivalently $X(e) \in \{0, Y(e)\}$ for all $e \in E$.

- **Composition:** $X \circ Y \in \{+, -, 0\}^E$ is defined coordinatewise by

    $$
    (X \circ Y)(e) = \begin{cases} X(e) & \text{if } X(e) \neq 0, \\ Y(e) & \text{if } X(e) = 0. \end{cases}
    $$

    Composition is associative with identity $0$, satisfies $(X \circ Y)^+ = X^+ \cup (Y^+ \setminus X^-)$ and $(X \circ Y)^- = X^- \cup (Y^- \setminus X^+)$, and is commutative precisely when $S(X, Y) = \emptyset$ (in which case $X \circ Y$ is the conformal join of $X$ and $Y$).

- **Signed orthogonality:** $X \perp Y$ holds if either $\underline{X} \cap \underline{Y} = \emptyset$, or there exist $e, f \in \underline{X} \cap \underline{Y}$ such that $X(e) = Y(e)$ and $X(f) = -Y(f)$ (equivalently, $\{X(e) Y(e) : e \in \underline{X} \cap \underline{Y}\}$ is either empty or equals $\{+, -\}$). For any family $\mathcal{S} \subseteq \{+, -, 0\}^E$, its **orthogonal complement** is

    $$
    \mathcal{S}^\perp = \{Y \in \{+, -, 0\}^E : X \perp Y \text{ for all } X \in \mathcal{S}\}.
    $$

In particular, $X \perp Y$ forbids a single-element intersection $|\underline{X} \cap \underline{Y}| = 1$ and remains well-defined on infinite ground sets without finiteness of $\underline{X} \cap \underline{Y}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§3.1, 3.4, and 3.7, <https://doi.org/10.1017/CBO9780511586507>.
- Robert G. Bland and Michel Las Vergnas, "Orientability of matroids", *Journal of Combinatorial Theory, Series B* 24(1) (1978), 94–123, §§2–3, <https://doi.org/10.1016/0095-8956(78)90080-1>.
- Jon Folkman and Jim Lawrence, "Oriented matroids", *Journal of Combinatorial Theory, Series B* 25(2) (1978), 199–236, §2, <https://doi.org/10.1016/0095-8956(78)90039-4>.
