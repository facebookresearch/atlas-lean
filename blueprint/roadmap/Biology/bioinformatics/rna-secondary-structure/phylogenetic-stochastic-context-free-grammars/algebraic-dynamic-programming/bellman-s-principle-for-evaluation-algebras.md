# Bellman's principle for evaluation algebras

This page gives the algebraic dynamic programming form of Bellman's principle of optimality. It is a property that an evaluation algebra and its objective function can have, and it is stated in terms of lists of answers.

**Setting and notation.** Let $\varepsilon$ be a $\Sigma$-evaluation algebra over a signature $\Sigma$, as in an algebraic dynamic programming problem. It interprets each function symbol of $\Sigma$ as a function on a value set. It also carries an objective function $h$ that maps lists of values to lists of values.

In the formulas below, a $k$-ary function symbol $f$ of $\Sigma$ stands for its interpretation in $\varepsilon$. An answer list is a list of values.

For answer lists $z_1, \dots, z_k$, the list $[\, f(x_1, \dots, x_k) \mid x_1 \leftarrow z_1, \dots, x_k \leftarrow z_k \,]$ contains $f(x_1, \dots, x_k)$ for every choice of an element $x_i$ of each list $z_i$, with duplicates kept.

**Definition.** An evaluation algebra satisfies Bellman's principle if, for every $k$-ary function $f$ in $\Sigma$ and all answer lists $z_1, \dots, z_k$,

$$h[\, f(x_1, \dots, x_k) \mid x_1 \leftarrow z_1, \dots, x_k \leftarrow z_k \,] = h[\, f(x_1, \dots, x_k) \mid x_1 \leftarrow h(z_1), \dots, x_k \leftarrow h(z_k) \,],$$

and $h(z \mathbin{+\!\!+} z') = h(h(z) \mathbin{+\!\!+} h(z'))$, where $\mathbin{+\!\!+}$ is list concatenation and $\leftarrow$ list membership.

When Bellman's principle holds, the yield parser can evaluate candidates bottom-up and apply $h$ to every intermediate list of alternatives without changing the result, which yields the usual polynomial dynamic programming recurrences derived mechanically from the grammar. Examples on the same grammar: base-pair maximization (objective $\max$), counting (objective summation, every candidate valued $1$), enumeration and pretty-printing (objective identity). With a non-redundant grammar the counting algebra returns the size of the search space in polynomial time, whereas the redundant Nussinov grammar assigns several trees to the same structure and overcounts.

## Depends on

- [Algebraic dynamic programming problem](algebraic-dynamic-programming-problem.md)
- [The Nussinov recursion](../../nussinov-algorithm-for-rna-secondary-structure/nussinov.md)

## Proof depends on

None.

## Expansion

The first identity of the definition says that choosing early among the alternatives for subproblems loses nothing, and the second that choosing over a union can be done piecewise; together they let the objective be pushed inside the recursion. For minimization or maximization they amount to monotonicity of each evaluation function in each argument.

## Sources

- P. Steffen, R. Giegerich, "Versatile and declarative dynamic programming using pair algebras", BMC Bioinformatics 6 (2005) 224, Definition 2, <https://doi.org/10.1186/1471-2105-6-224> (PMC1261154).
