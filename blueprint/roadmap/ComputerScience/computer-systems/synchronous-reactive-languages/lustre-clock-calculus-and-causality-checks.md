# Lustre's clock calculus and causality checks

A Lustre program is accepted only if it passes static checks guaranteeing that every cycle can be computed in bounded memory by a single loop: each local and output variable has exactly one definition, operators combine flows on the same clock, and every cyclic dependency passes through a $\mathtt{pre}$.

The compiler requires:

- **definition checking**: every local and output variable has exactly one equational definition;
- **no recursive node calls**, so that the network is static;
- **clock consistency** (the clock calculus, below);
- **no uninitialized expressions**: expressions that may yield $\mathit{nil}$ are rejected where they concern clocks, outputs or assertions;
- **no cyclic definitions**: every cycle in the dependency network contains at least one $\mathtt{pre}$.

The **clock calculus** associates a clock with every expression and checks that every primitive operator with several arguments applies to operands with the same clock, that the operand of $\mathtt{current}$ is not on the basic clock of its node, and that the operands of a node call meet the clock requirements of the node's header. Since equality of boolean flows is undecidable in general, "same clock" is decided conservatively: two clocks are the same exactly when their defining boolean expressions can be unified by syntactic substitution. For instance, with $y = b + c$, the expressions $a \mathbin{\mathtt{when}} (y > z)$ and $d \mathbin{\mathtt{when}} (b + c > z)$ have the same clock, while $e \mathbin{\mathtt{when}} (z < y)$ is considered to have a different one.

Why clocks are checked: with $b = \mathit{true} \mathbin{\mathtt{->}} \mathtt{not}\ \mathtt{pre}(b)$, the program $y = x + (x \mathbin{\mathtt{when}} b)$ adds a flow to a sampled copy of itself, so a data operator combines two flows on distinct clocks. Under plain data-flow semantics the program has a meaning, but it adds values of $x$ taken at instants ever further apart, so a program that runs for ever needs unbounded memory and cannot be compiled into bounded-memory code; it is rejected.

Why cycles must contain $\mathtt{pre}$: in Kahn's semantics $X = 3 * X + 1$ means its least solution in the prefix order, the empty sequence, a deadlock. The check also rejects structural cycles that are not true deadlocks, such as

$$X = \mathtt{if}\ C\ \mathtt{then}\ Y\ \mathtt{else}\ 2, \qquad Y = \mathtt{if}\ C\ \mathtt{then}\ 2\ \mathtt{else}\ X,$$

because deciding which cycles deadlock is undecidable in general.

After all nodes are expanded in place, a program passing these checks compiles to an infinite loop whose body computes one basic cycle: the outputs and as few locals as possible, implementing memories for $\mathtt{pre}$ or temporary buffers, are updated in an order consistent with the dependencies, which the checks guarantee to exist.

## Depends on

- [Lustre: flows, clocks and temporal operators](lustre-flows-clocks-and-temporal-operators.md)
- [The Kahn principle](../../concurrent-systems-and-protocols/kahn-process-networks/kahn-principle.md)

## Proof depends on

None.

## Expansion

Derived here; no cited source states it. Write $x_k$ for the $k$-th value of $x$. Since $b$ has the values $(\mathit{true}, \mathit{false}, \mathit{true}, \mathit{false}, \dots)$, the flow $x \mathbin{\mathtt{when}} b$ has the values $(x_1, x_3, x_5, \dots)$; plain data-flow semantics pairs the $n$-th values of the two operands of $+$, so the $n$-th value of $y$ is $x_n + x_{2n-1}$ and needs the $n$-th and the $(2n-1)$-th values of $x$. When $x_{2n-1}$ arrives, the $n - 1$ values $x_{n+1}, \dots, x_{2n-1}$ are still needed for later values of $y$, so no bounded memory suffices.

## Sources

- [N. Halbwachs, P. Caspi, P. Raymond and D. Pilaud, "The synchronous data flow programming language LUSTRE", *Proceedings of the IEEE* 79(9):1305–1320, 1991](https://doi.org/10.1109/5.97300): Section III.A (static verifications: definition checking, no recursive calls, clock consistency, no uninitialized expressions, no cyclic definitions, the $X = 3*X+1$ and conditional examples; the clock calculus rules, syntactic unification of clocks and its example; the $y = x + (x \mathbin{\mathtt{when}} b)$ example), Section III.B (node expansion) and Section III.C (single-loop code; ordering guaranteed by the static checks), pp. 1310–1311
- [N. Halbwachs, P. Caspi, P. Raymond and D. Pilaud, "The synchronous data flow programming language LUSTRE", *Proceedings of the IEEE* 79(9):1305–1320, 1991 — readable copy](http://homepage.divms.uiowa.edu/~tinelli/classes/181/Fall15/Papers/Halb91.pdf)
