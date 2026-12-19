# Wadsworth's approximation theorem

In Scott's model D-infinity built with the standard initial projection pair, the meaning of a lambda term is the least upper bound of the meanings of its finite approximants. The set of approximants always contains the bottom approximant and is directed.

**Theorem (Wadsworth, 1976).** Let $D_0$ be a complete lattice with at least two elements, let $D_{n+1} = [D_n \to D_n]$, and let $D_\infty$ be Scott's inverse limit built from the standard initial projection pair $i_0 : D_0 \to D_1$, $i_0(x) = \lambda y.\, x$, and $j_0 : D_1 \to D_0$, $j_0(f) = f(\bot)$, lifted level by level. Interpret untyped lambda terms in $D_\infty$ with environments $\rho$ as usual, and extend the interpretation to $\bot$-terms (lambda terms that may contain a constant $\bot$) by $[\![\bot]\!]_\rho = \bot$. The approximate normal forms are the $\bot$-terms $\bot$ and $\lambda x_1 \dots x_n.\, y\, A_1 \cdots A_m$ ($n, m \ge 0$, $y$ a variable) with every $A_i$ an approximate normal form. For $\bot$-terms let $P \preceq Q$ mean that $P$ is obtained from $Q$ by replacing some subterm occurrences by $\bot$. The set of approximants of a lambda term $M$ is

$$
\mathcal{A}(M) = \{ A : A \text{ an approximate normal form and } A \preceq M' \text{ for some } M' \text{ with } M \twoheadrightarrow_\beta M' \}.
$$

Then for every $M$: (i) $\bot \in \mathcal{A}(M)$, so $\mathcal{A}(M)$ is nonempty, and $\mathcal{A}(M)$ is directed under $\preceq$; (ii) for every environment $\rho$ the set $\{ [\![A]\!]_\rho : A \in \mathcal{A}(M) \}$ is directed in $D_\infty$ and

$$
[\![M]\!]_\rho = \bigsqcup_{A \in \mathcal{A}(M)} [\![A]\!]_\rho .
$$

For an unsolvable term such as $\Omega = (\lambda x.\, x x)(\lambda x.\, x x)$ one has $\mathcal{A}(\Omega) = \{\bot\}$, so $[\![\Omega]\!]_\rho = \bot$.

## Expansion

Part (i): $\bot \preceq M$, and any two approximants $A_1 \preceq M_1$ and $A_2 \preceq M_2$ of $M$ have a common upper bound. By the Church–Rosser theorem $M_1$ and $M_2$ have a common reduct $M_3$. An approximant of a term remains an approximant of each of its reducts, because the non-$\bot$ part of an approximate normal form contains no redex, so every contraction happens inside a part replaced by $\bot$. The two approximants of $M_3$ are compatible, and their join is again an approximant.

Part (ii): the inequality $\sqsupseteq$ holds because $A \preceq M'$ gives $[\![A]\!]_\rho \sqsubseteq [\![M']\!]_\rho = [\![M]\!]_\rho$, by monotonicity of the interpretation in $\preceq$ and soundness of $\beta$ in $D_\infty$. For $\sqsubseteq$, Wadsworth uses labelled terms whose labels record projections onto the finite levels $D_n$. Every labelled term is strongly normalizing for labelled reduction, so each projection of $[\![M]\!]_\rho$ is the interpretation of a labelled normal form, and erasing labels below $\bot$ turns that normal form into an approximant. Since $D_\infty$ is the supremum of its projections, $[\![M]\!]_\rho$ is at most the join of the approximants' values. The characterization of equality in $D_\infty$ by Böhm trees is the separate theorem [Hyland–Wadsworth: H* is the theory of D-infinity](h-star-is-the-theory-of-d-infinity.md), which uses this one.

Key unstated prerequisites needed before this node is ready for formalization:

- The construction of $D_\infty$ from the standard initial projection pair, and its continuous application and abstraction maps.
- $\bot$-terms, approximate normal forms, the order $\preceq$ and the approximant sets $\mathcal{A}(M)$.
- The Church–Rosser theorem and stability of approximants under reduction.
- Labelled reduction indexed by projection levels and its strong normalization.

## Depends on

- [Scott's D-infinity is isomorphic to its function space](../../../programming-language-semantics/domain-theoretic-models/scott-s-d-infinity-is-isomorphic-to-its.md)
- [D-infinity is a model of the beta-eta calculus](../../../programming-language-semantics/domain-theoretic-models/d-infinity-is-a-model-of-the-beta-eta-calculus.md)
- [β-reduction](../beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

- [Scott's D-infinity is isomorphic to its function space](../../../programming-language-semantics/domain-theoretic-models/scott-s-d-infinity-is-isomorphic-to-its.md)
- [D-infinity is a model of the beta-eta calculus](../../../programming-language-semantics/domain-theoretic-models/d-infinity-is-a-model-of-the-beta-eta-calculus.md)
- [β-reduction](../beta-reduction-and-confluence/beta-reduction.md)
- [Church–Rosser theorem for β-reduction](../beta-reduction-and-confluence/church-rosser-theorem-for-beta-reduction.md)
- [Head normal forms and solvable terms](../solvability-and-bohm-s-theorem/head-normal-forms-and-solvable-terms.md)

## Sources

- C. P. Wadsworth, "The relation between computational and denotational properties for Scott's $D_\infty$-models of the lambda-calculus", *SIAM Journal on Computing* 5(3) (1976), 488–521, [https://doi.org/10.1137/0205036](https://doi.org/10.1137/0205036) (the approximation theorem for $D_\infty$ built from the standard initial projection pair).
