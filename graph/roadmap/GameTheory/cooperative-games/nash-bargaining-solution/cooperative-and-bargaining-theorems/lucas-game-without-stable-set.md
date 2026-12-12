# Lucas' game without a von Neumann-Morgenstern solution

Lucas constructed a ten-player transferable-utility game with no von Neumann-Morgenstern stable set, settling negatively the long-open question of whether every cooperative game has a solution in their sense.

**Setting.** Let $(N,v)$ be a TU game with finite $N$ and $v(\emptyset)=0$, and let $I(v)=\{x\in\mathbb{R}^N:x(N)=v(N),\ x_i\ge v(\{i\})\ \forall i\}$ be its imputation set, where $x(S)=\sum_{i\in S}x_i$. For $x,y\in I(v)$, $x$ dominates $y$ via a nonempty coalition $S$ if $x(S)\le v(S)$ and $x_i>y_i$ for all $i\in S$; $x$ dominates $y$ if this holds for some $S$. A stable set is $K\subseteq I(v)$ such that no element of $K$ dominates another (internal stability) and every $y\in I(v)\setminus K$ is dominated by some element of $K$ (external stability).

**Theorem (Lucas 1969).** There is a TU game with $|N|=10$ that has no stable set.

**Conventions.** Every stable set contains the core, and Lucas's game has a nonempty core; the obstruction comes from imputations outside the core that cannot be handled consistently.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Specify the ten-player characteristic function explicitly, with a few coalitions of positive worth arranged cyclically.
- Show that any stable set must contain the core and must also contain specific regions of the imputation set forced by external stability.
- Derive a contradiction: the forced regions dominate one another or leave some imputations undominated, violating internal or external stability.

## Sources

- Lucas, W. F. (1969). The proof that a game may not have a solution. Transactions of the American Mathematical Society 137, 219-229. [doi:10.1090/s0002-9947-1969-0237183-x](https://doi.org/10.1090/s0002-9947-1969-0237183-x)
