# Sethi–Ullman: optimal code generation for expression trees

For an expression tree with distinct variables at its leaves, a bottom-up labelling gives the least number of registers needed without stores, and a label-driven algorithm with explicit spills gives a shortest program for every register bound.

**Theorem (Sethi and Ullman, 1970).** Let $T$ be a binary tree whose interior nodes are labelled by binary operator symbols and whose leaves are labelled by pairwise distinct variables, each held in its own memory location. The machine has $r \ge 1$ interchangeable registers and four kinds of instructions, each counted as one instruction: $\mathrm{LOAD}\; m, R$ ($R := m$), $\mathrm{STORE}\; R, m$ ($m := R$), $\mathrm{OP}\; R, m$ ($R := R \mathbin{\mathrm{op}} m$) and $\mathrm{OP}\; R, R'$ ($R := R \mathbin{\mathrm{op}} R'$), so the left operand of every operation and its result are in a register. A program *computes* $T$ if, interpreting variables as distinct indeterminates and operator symbols as free (no algebraic identities, in particular no commutativity), it ends with the value of $T$ as a formal term in some register; memory locations other than the leaves may be used as temporaries. Label the nodes by $\ell(v) = 1$ for a leaf that is a left child or the root, $\ell(v) = 0$ for a leaf that is a right child, and for an interior node with left child $v_1$ and right child $v_2$

$$
\ell(v) = \begin{cases} \max(\ell(v_1), \ell(v_2)) & \text{if } \ell(v_1) \neq \ell(v_2), \\ \ell(v_1) + 1 & \text{if } \ell(v_1) = \ell(v_2). \end{cases}
$$

1. (Registers without stores.) $T$ can be computed by a program with no $\mathrm{STORE}$ instruction using $r$ registers if and only if $r \ge \ell(\mathrm{root})$.
2. (Shortest programs.) For every $r \ge 1$, the Sethi–Ullman algorithm produces a program computing $T$ with $r$ registers whose number of instructions is the minimum over all programs computing $T$ with $r$ registers. The algorithm and the labelling run in time linear in the number of nodes of $T$.

## Expansion

The algorithm generates code for a node $v$ with children $v_1, v_2$ into a register as follows. If $v_2$ is a leaf, it generates code for $v_1$ and then $\mathrm{OP}\; R, m_{v_2}$. If $\ell(v_1)$ and $\ell(v_2)$ are both at least $r$, it generates code for $v_2$ with all $r$ registers, stores the result in a fresh temporary $m$, generates code for $v_1$, and ends with $\mathrm{OP}\; R, m$; this is the only place a store is introduced. Otherwise it evaluates the child with the larger label first, keeps its result in one register, evaluates the other child with the remaining registers and combines them with $\mathrm{OP}\; R, R'$, keeping the left operand as the destination. When $r \ge \ell(\mathrm{root})$ no store is generated, which gives the "if" direction of part 1.

The lower bounds are proved by induction on $T$ with an exchange argument: any program computing $T$ can be rearranged, without increasing its length or its register usage, so that it evaluates each subtree contiguously, and then the cost of the root splits into the costs of the two subtrees plus the combining instruction and any forced load and store. Both lower bounds use the hypotheses that leaves are distinct and operators are free: with a repeated subexpression a program may compute it once and reuse it, and with algebraic identities a program may skip subtrees altogether, as in $x - x = 0$.

Key unstated prerequisites needed before this node is ready for formalization:

- The machine model, straight-line programs, and the free-algebra notion of a program computing a tree.
- The labelling function and the store-free evaluation order, with the register lower bound.
- The code-generation algorithm with its spill rule, and the exchange argument showing that its output has minimum length.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Sethi and J. D. Ullman, "The generation of optimal code for arithmetic expressions", *Journal of the ACM* 17(4) (1970), 715–728, [https://doi.org/10.1145/321607.321620](https://doi.org/10.1145/321607.321620) (the labelling algorithm, the minimal-register result for evaluation without stores, and the optimality of the generated programs for expressions without common subexpressions and with operators having no algebraic properties).
