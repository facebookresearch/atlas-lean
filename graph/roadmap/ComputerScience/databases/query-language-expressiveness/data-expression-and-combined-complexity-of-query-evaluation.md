# Data, expression and combined complexity of query evaluation

This node collects the complexity measures of query evaluation and the data complexity of the relational
algebra.

## Expansion

1. **Measures.** The model-checking definition covers fixed sentences, fixed structures, and varying pairs, with positive encoding lengths. For relation-valued queries, distinguish deciding whether a tuple belongs to the answer from materializing the whole answer relation.
2. **Fixed-query database bound.** Establish that each fixed relational-algebra or safe-range calculus query $q$, including queries with constants, produces its answer $q(I)$ in time $O((|\mathrm{adom}(I)|+1)^k(\lVert I\rVert+1)^c)$ for some $k$ and $c$ depending only on $q$. Here $\mathrm{adom}(I)$ is the set of values occurring in the instance’s tuples, and $\lVert I\rVert$ is the instance encoding length. Account for empty active domains, query constants absent from the instance, and output cost. The fixed-sentence polynomial-time result does not establish this database bound, and query-dependent exponents do not give a polynomial combined-time bound.
3. **First-order bounds and calculus transfer.** The circuit page gives nonuniform $\mathrm{AC}^0$ data complexity. Establish the uniform $\mathrm{AC}^0$ bound. To complete the combined and expression $\mathrm{PSPACE}$ bounds, establish polynomial-space membership and justify hardness using the fixed-structure translation, its polynomial-time construction, and $\mathrm{PSPACE}$-hardness of quantified Boolean truth. To transfer these results to relational calculus, specify the active-domain and constants conventions and justify the translations and their resource costs for the respective complexity measures.
4. **Statement prerequisite: Algorithm cost model.** Specify the database computational model, including the encoding and cost of accessing and comparing values, and the cost of writing the answer relation.

## Depends on


- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)
- [Relational algebra queries](../relational-algebra/expr.md)
- [Data, expression, and combined model-checking complexity](model-checking-complexity-measures.md)

## Proof depends on

- [Polynomial-time evaluation of a fixed first-order sentence](fixed-fo-sentence-polynomial-time.md)
- [Constant-depth circuits for fixed first-order sentences](fo-data-complexity-nonuniform-ac0.md)
- [Quantified Boolean truth on a fixed two-element structure](qbf-on-a-two-element-structure.md)

## Sources

- Elements of Finite Model Theory (Libkin) — Leonid Libkin, Springer 2004; author's copy, Section 6.1 (data, expression and combined complexity, p. 87), Proposition 6.6 (time $O(\lVert \Phi \rVert \cdot \lVert \mathcal{A} \rVert^k)$ for a sentence of width $k$), Corollary 6.5 and Section 6.4 (AC$^0$), Theorem 6.16 and Corollary 6.17 (PSPACE-completeness). <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>
