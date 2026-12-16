# Polyhedrality of the Chvátal–Gomory closure

Although the Chvátal–Gomory elementary closure of a rational polyhedron intersects infinitely many cuts, it is always a rational polyhedron given by rounding down the right-hand side of any integral-matrix totally dual integral description.

Let $n \ge 0$ and let $P \subseteq \mathbb{R}^n$ be a rational polyhedron. Then:

1. If $A x \le b$ ($A \in \mathbb{Z}^{m \times n}$, $b \in \mathbb{Q}^m$) is any totally dual integral defining system for $P$, then

$$
P' = \{ x \in \mathbb{R}^n : A x \le \lfloor b \rfloor \},
$$

where $\lfloor b \rfloor$ denotes the componentwise floor of $b$.

2. In particular, $P'$ is a rational polyhedron.

## Proof idea

By the Giles–Pulleyblank theorem, every rational polyhedron $P$ admits a TDI system $A x \le b$ with $A$ integral (and if $P = \emptyset$, $P' = \emptyset$ is trivially rational). Every row $a_i^\top x \le \lfloor b_i \rfloor$ is a valid Chvátal–Gomory cut for $P$, so $P' \subseteq \{ x : A x \le \lfloor b \rfloor \}$. Conversely, let $c \in \mathbb{Z}^n$ and $\delta \in \mathbb{R}$ satisfy $c^\top x \le \delta$ for all $x \in P$. Since $P$ is nonempty and $c^\top x$ is bounded above on $P$, total dual integrality of $A x \le b$ supplies an integral vector $y \in \mathbb{Z}_{\ge 0}^m$ with $A^\top y = c$ and $b^\top y = \max_{x \in P} c^\top x \le \delta$. For every $x$ with $A x \le \lfloor b \rfloor$, since $y \in \mathbb{Z}_{\ge 0}^m$ we obtain

$$
c^\top x = y^\top A x \le y^\top \lfloor b \rfloor \le \lfloor y^\top b \rfloor \le \lfloor \delta \rfloor.
$$

Thus $\{ x : A x \le \lfloor b \rfloor \} \subseteq P'$.

## Depends on

- [Chvátal–Gomory elementary closure and rank](chvatal-gomory-elementary-closure.md)
- [Totally dual integral system](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/is-tdi.md)

## Proof depends on

- [Hilbert bases and the Giles–Pulleyblank TDI theorem](hilbert-basis-and-giles-pulleyblank-tdi-theorem.md)
- [Correctness of branch and bound and validity of Chvátal–Gomory cuts](../../../Geometry/convex-geometry/linear-and-integer-optimization/integer-programming/branch-and-bound-and-chvatal-gomory-cuts.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- A. Schrijver, "On cutting planes", *Annals of Discrete Mathematics* 9 (1980), 291–296, Theorem 1, <https://doi.org/10.1016/S0167-5060(08)70085-2>
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 23 (§23.1), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 5, <https://doi.org/10.1007/978-3-319-11008-0>
