# Marx: Conditional XPath is expressively complete for first-order logic

Conditional XPath, the navigational core of XPath extended with conditional transitive closures of the child and sibling steps, defines exactly the first-order definable sets of nodes and binary relations over finite ordered unranked trees.

**Theorem (Marx, 2005).** Consider finite ordered unranked trees with labels from a finite alphabet, as first-order structures with the descendant relation (the transitive, irreflexive closure of the child relation), the following-sibling relation (the transitive, irreflexive closure of the next-sibling relation), equality and unary label predicates. *Conditional XPath* has node expressions $\varphi ::= p \mid \top \mid \neg \varphi \mid \varphi \wedge \varphi \mid \langle \alpha \rangle$ for labels $p$, and path expressions

$$
\alpha ::= a \mid (a/?\varphi)^{+} \mid ?\varphi \mid \alpha / \alpha \mid \alpha \cup \alpha, \qquad a \in \{\downarrow, \uparrow, \rightarrow, \leftarrow\},
$$

where $\downarrow$ and $\uparrow$ are the child and parent steps, $\rightarrow$ and $\leftarrow$ the immediate next-sibling and previous-sibling steps, $?\varphi$ denotes $\{(x, x) : x \text{ satisfies } \varphi\}$, $/$ is composition, $\langle \alpha \rangle$ holds at $x$ if $(x, y) \in \alpha$ for some $y$, and $(a/?\varphi)^{+}$ is the set of pairs $(x, y)$ such that there are $n \ge 1$ and nodes $x = x_0, x_1, \dots, x_n = y$ with $(x_{i-1}, x_i)$ an $a$-step and $\varphi$ true at every $x_i$ for $1 \le i \le n$ (including the target $y$, excluding the source $x$). Then:

1. a set of nodes is definable by a first-order formula $\varphi(x)$ over this signature if and only if it is defined by a Conditional XPath node expression;
2. a binary relation on nodes is definable by a first-order formula $\varphi(x, y)$ over this signature if and only if it is defined by a Conditional XPath path expression (the diagonal $x = y$ is defined by $?\top$).

These equivalences depend on the conditional closures being taken over the immediate steps: replacing $\rightarrow$ by its transitive closure inside $(\,\cdot\,/?\varphi)^{+}$ would change the operator.

## Expansion

From Conditional XPath to first-order logic the translation is by induction: an immediate step is first-order definable from the transitive relations (for instance $y$ is a child of $x$ iff $x$ is a proper ancestor of $y$ and no node lies strictly between them), and $(a/?\varphi)^{+}$ holds iff $y$ is reached by the transitive version of $a$ and $\varphi$ holds at $y$ and at every node strictly between $x$ and $y$ on that ancestor or sibling chain. The converse rests on expressive completeness over linear orders: on each ancestor path and each sibling sequence, the conditional closures act as the strict until and since operators of temporal logic, which by Kamp's theorem are expressively complete for first-order logic over finite linear orders. Marx's proof combines this with a decomposition of first-order formulas over trees into formulas speaking about ancestor paths and sibling sequences, first for one free variable and then, using the node expressions at the endpoints and composition, for two free variables.

Key unstated prerequisites needed before this node is ready for formalization:

- Syntax and semantics of Conditional XPath node and path expressions, with the endpoint convention of the conditional closures.
- Kamp's theorem: temporal logic with strict until and since is expressively complete for first-order logic over linear orders.
- The decomposition of first-order formulas over trees into formulas along ancestor paths and sibling sequences.

## Depends on

None.

## Proof depends on

- [LTL translates into first-order logic of order](../../../../Logic/temporal-logic/temporal-specification/ltl-translates-into-first-order-logic-of-order.md)

## Sources

- M. Marx, "Conditional XPath", ACM Transactions on Database Systems 30(4) (2005), pp. 929–959, [doi:10.1145/1114244.1114247](https://doi.org/10.1145/1114244.1114247) (the expressive completeness theorem for Conditional XPath with respect to first-order logic).
