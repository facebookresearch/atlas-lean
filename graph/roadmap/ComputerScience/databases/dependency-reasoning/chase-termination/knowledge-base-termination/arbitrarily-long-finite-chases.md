# A terminating knowledge base with arbitrarily long fair chases

Take distinct constants $a,b,c$, unary predicates $\mathrm{Real},\mathrm{Brake}$ and a binary predicate $E$. The database consists of the six facts

$$
\mathrm{Real}(a),\quad E(a,c),\quad E(c,b),\quad \mathrm{Real}(c),\quad E(b,b),\quad \mathrm{Brake}(b).
$$

The rule set consists of the following two rules, with all free variables universally quantified:

$$
\mathrm{Real}(x)\land E(x,y)\land\mathrm{Real}(y)\land\mathrm{Brake}(z)
\;\longrightarrow\;\exists v\,\bigl(E(y,v)\land E(v,z)\land\mathrm{Real}(v)\bigr),
$$

$$
\mathrm{Brake}(x)\;\longrightarrow\;\mathrm{Real}(x).
$$

Every fair restricted chase sequence of this knowledge base terminates. Yet for every integer $k\ge 1$ there is such a sequence that applies the first rule $k$ times and then the second rule once, at which point it terminates.

## Depends on

- [Restricted chase sequences and universal termination](../restricted-chase-sequences.md)

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), §1, Example 2 and the paragraph following it.
