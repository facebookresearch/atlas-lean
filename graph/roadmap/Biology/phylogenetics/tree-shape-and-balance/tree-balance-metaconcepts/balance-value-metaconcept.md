# Balance value metaconcept

**Setting.** A *rooted tree* has exactly one vertex of in-degree $0$, the root, a unique path from the root to every vertex, and no vertex of out-degree $1$; $\mathcal{T}^\ast_n$ ($n\ge1$) is the set of isomorphism classes of rooted trees with $n$ leaves and $\mathcal{BT}^\ast_n\subseteq\mathcal{T}^\ast_n$ the binary ones, in which every inner vertex has two children. For $n=1$ the tree is a single vertex, at once root and leaf, with no inner vertex. For an inner vertex $v$ of $T\in\mathcal{BT}^\ast_n$ with children $v_1,v_2$, let $n_{v_i}$ be the number of leaves below $v_i$; the **balance value** of $v$ is $b_T(v)=|n_{v_1}-n_{v_2}|$, a nonnegative integer.

**Definition.** The *balance value sequence* $\mathcal{B}(T)$ is the list of the balance values of the $n-1$ inner vertices of $T$ in ascending order. For a function $f:\mathbb{R}_{\ge0}\to\mathbb{R}$, the (first-order) **balance value metaconcept** is the real-valued tree shape statistic on $\mathcal{BT}^\ast_n$

$$\Phi^{\mathcal{B}}_f(T)=\sum_{v\ \text{inner}} f\big(b_T(v)\big)=\sum_{i=1}^{n-1} f\big(\mathcal{B}(T)_i\big).$$

For $n=1$ the sum is empty and $\Phi^{\mathcal{B}}_f(T)=0$. Properties of $f$ such as being increasing or convex are understood on $\mathbb{R}_{\ge0}$.

A shape in $\mathcal{BT}^\ast_n$ is represented by a plane tree whose leaves carry no label, with the two children of each inner vertex in a fixed order; plane trees that differ by exchanging the children of vertices have the same balance value sequence and the same value of $\Phi^{\mathcal{B}}_f$.

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Section 2.1: rooted trees (pp. 3–4), balance values (p. 4), the balance value sequence (p. 7) and the metaconcept of order one with $f$ defined on $\mathbb{R}_{\ge c}$, $c=0$ (p. 8).
