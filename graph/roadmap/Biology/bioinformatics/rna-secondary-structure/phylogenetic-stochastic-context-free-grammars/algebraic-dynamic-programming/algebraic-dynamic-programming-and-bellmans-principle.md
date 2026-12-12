# Algebraic dynamic programming and Bellman's principle

**Definition 1 (algebraic dynamic programming).** An ADP problem is specified by a signature $\Sigma$ over an input alphabet $\mathcal{A}$, a tree grammar $\mathcal{G}$ over $\Sigma$, and a $\Sigma$-evaluation algebra $\varepsilon$, which interprets each function symbol of $\Sigma$ as a function on a value set and carries an objective function $h$ mapping lists of values to lists of values. An instance is a string $w \in \mathcal{A}^*$; its search space $\mathcal{G}(w)$ is the set of trees of $\mathcal{G}$ whose yield is $w$. Solving an ADP problem is computing

$$h\big\{\, \varepsilon(t) \mid t \in \mathcal{G}(w) \,\big\}$$

in polynomial time and space with respect to $|w|$.

**Definition 2 (Bellman's principle).** An evaluation algebra satisfies Bellman's principle if, for every $k$-ary function $f$ in $\Sigma$ and all answer lists $z_1, \dots, z_k$,

$$h[\, f(x_1, \dots, x_k) \mid x_1 \leftarrow z_1, \dots, x_k \leftarrow z_k \,] = h[\, f(x_1, \dots, x_k) \mid x_1 \leftarrow h(z_1), \dots, x_k \leftarrow h(z_k) \,],$$

and $h(z \mathbin{+\!\!+} z') = h(h(z) \mathbin{+\!\!+} h(z'))$, where $\mathbin{+\!\!+}$ is list concatenation and $\leftarrow$ list membership.

When Bellman's principle holds, the yield parser can evaluate candidates bottom-up and apply $h$ to every intermediate list of alternatives without changing the result. Given grammar and signature, the traditional dynamic programming recurrences can be derived mechanically to implement the yield parser. Examples on the same grammar: base-pair maximization (objective $\max$), counting (objective summation, every candidate valued $1$), enumeration and pretty-printing. For the non-redundant grammar wuchty98, $[\mathrm{length}(\mathrm{wuchty98}(\mathit{enum}, w))] = \mathrm{wuchty98}(\mathit{count}, w)$, where the right-hand side is polynomial to compute. The case analysis in the Nussinov algorithm is redundant: even the sequence aa is assigned two trees which denote the same structure, and the number of structures considered by the Nussinov algorithm, computed with a counting algebra, is much larger than the size of the search space ("In-depth search space analysis").

## Depends on

- [The Nussinov recursion](../../nussinov-algorithm-for-rna-secondary-structure/nussinov.md)

## Related topics

- [Signature over an alphabet (algebraic dynamic programming)](../signature.md)
- [Tree grammar (algebraic dynamic programming)](../tree-grammar.md)
- [Evaluation algebra (algebraic dynamic programming)](../eval-algebra.md)
- [Search space of an instance (algebraic dynamic programming)](../search-space.md)
- [Solution of an algebraic dynamic programming instance](../is-solution.md)
- [Bellman's principle (algebraic dynamic programming)](../satisfies-bellman.md)
- [Bellman's principle lets the yield parser apply the objective at every step](../solve-eq.md)
- [The yield parser solves ADP problems that satisfy Bellman's principle](../is-solution-solve.md)
- [Maximization algebras with monotone functions satisfy Bellman's principle](../satisfies-bellman-maximize.md)
- [The counting algebra satisfies Bellman's principle](../satisfies-bellman-count.md)
- [The counting algebra returns the size of the search space](../solve-count.md)

## Sources

- P. Steffen, R. Giegerich, "Versatile and declarative dynamic programming using pair algebras", BMC Bioinformatics 6 (2005) 224, Definitions 1-3 and Theorem 1, and "In-depth search space analysis", <https://doi.org/10.1186/1471-2105-6-224> (PMC1261154).
