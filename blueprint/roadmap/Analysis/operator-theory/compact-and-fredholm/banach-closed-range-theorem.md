# The closed range theorem for Banach-space operators

Let $X$ and $Y$ be Banach spaces over the same field $\mathbb K=\mathbb R$ or $\mathbb C$, and let $T:X\to Y$ be bounded and linear. Write $X^*$ and $Y^*$ for the continuous $\mathbb K$-linear duals, and let $T':Y^*\to X^*$ be the Banach adjoint, $T'y^*=y^*\circ T$. The following are equivalent:

1. $\operatorname{ran}T$ is norm-closed in $Y$.
2. $\operatorname{ran}T'$ is norm-closed in $X^*$.
3. $\operatorname{ran}T'$ is closed for the weak-* topology $\sigma(X^*,X)$.

For every such $T$, the weak-* closure of $\operatorname{ran}T'$ is $(\ker T)^\perp$, the subspace of $X^*$ vanishing on $\ker T$. Under the equivalent closed range conditions, the range itself equals $(\ker T)^\perp$. No reflexivity or inner product is required.

## Proof sketch

The preannihilator in $X$ of $\operatorname{ran}T'$ is $\ker T$, since continuous linear functionals separate points of $Y$. A weak-* closed linear subspace of $X^*$ is the annihilator of its preannihilator: a weak-* continuous linear functional on $X^*$ is evaluation at an element of $X$, since continuity bounds it by finitely many evaluation seminorms. This gives the weak-* closure formula.

If $\operatorname{ran}T$ is closed, it is a Banach space. The open mapping theorem applied to $T:X\to\operatorname{ran}T$ gives a constant $C>0$ such that $\inf_{k\in\ker T}\|x-k\|\le C\|Tx\|$ for every $x$. For $x^*\in(\ker T)^\perp$, the functional $Tx\mapsto x^*(x)$ is therefore well defined and bounded. Hahn–Banach extends it to $Y$, giving $x^*=T'y^*$. Weak-* closedness implies norm closedness, since the norm topology is finer.

Conversely, suppose $\operatorname{ran}T'$ is norm-closed. Set $Z=\overline{\operatorname{ran}T}^{\|\cdot\|}$ and corestrict $T$ to $S:X\to Z$. Density makes $S'$ injective, and Hahn–Banach on $Z\subseteq Y$ shows $\operatorname{ran}S'=\operatorname{ran}T'$. This range and $Z^*$ are Banach spaces, so open mapping for $S':Z^*\to\operatorname{ran}S'$ gives $\|S'z^*\|\ge c\|z^*\|$ for some $c>0$. By Hahn–Banach separation the norm closure of $S$ of the open unit ball contains the open ball of radius $c$ in $Z$: otherwise a separating functional contradicts the lower bound (in the complex case use the complex-linear functional with the real separator as its real part, and use balance of the ball). Successively lift each residual within half its norm, with lifts of norm at most $2/c$ times the residual norm. Summing the lifts in $X$ gives an exact preimage in $X$ for every element of $Z$. Hence $\operatorname{ran}T=Z$.

## Depends on

- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md)
- [Topological annihilator](../../banach-spaces/duality-and-weak-topologies/annihilators-and-the-bipolar-theorem/topological-annihilator.md)

## Proof depends on

- [The Banach open mapping theorem](../bounded-operators/open-mapping-theorem-banach.md)
- [Hahn–Banach norm-preserving extension](../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)
- [Strict separation of a point from a closed convex set](../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Sources

- Walter Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, ISBN 0-07-054236-8 — [edition record](https://books.google.com/books?id=Sh_vAAAAMAAJ), Chapter 4, Theorems 4.7(b) and 4.12 for the weak-* closure, Theorem 4.13 (pp. 100–101) for surjectivity from the adjoint bound, and Theorem 4.14 (pp. 101–102) for the three equivalent closedness conditions and the range equality.
- Haim Brezis, [*Functional Analysis, Sobolev Spaces and Partial Differential Equations*](https://doi.org/10.1007/978-0-387-70914-7), Springer, 2011, §2.7, Theorem 2.19 (p. 46) and Remark 18 (p. 47): the closed range theorem and the distance-to-kernel estimate, specialized to the everywhere-defined bounded operator.
