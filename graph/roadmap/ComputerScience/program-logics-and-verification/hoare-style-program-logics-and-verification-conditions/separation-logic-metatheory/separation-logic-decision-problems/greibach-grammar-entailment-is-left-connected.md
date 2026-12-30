# The entailment problem of a binary Greibach grammar is progressing, left-connected and established

Let $G$ be a binary Greibach grammar with start nonterminal $S$, and let
$\hat 0 \not\approx \hat 1 * T(x, y, \hat 0, \hat 1) \vdash_{\mathcal{R}_G} S(x, y, \hat 0, \hat 1)$ be its
[entailment problem](entailment-problem-of-a-greibach-grammar.md).

**Theorem.** Every rule of $\mathcal{R}_G$ is progressing and established, and the four rules for $T$ are connected. As $T$ is the
only predicate on which the left-hand side depends, the entailment problem of $G$ is progressing, left-connected and established in the
sense of [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md).

The rule of a production $A_0 \to a A_1 \cdots A_n$ with $n \ge 2$ is not connected: the first argument $x_2$ of its second predicate atom
is not in the record $(\hat a, x_1)$. So the entailment problem of $G$ is in general not right-connected.

## Depends on

- [Entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md)
- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md)

## Proof depends on

None.

## Expansion

A good expansion checks the three conditions against Definition 4 of the source named on the page of the restrictions, and gives a page
to the fact that every predicate-less unfolding of an atom of $\mathcal{R}_G$ allocates the first argument of the atom.

## Sources

The main result is derived here. The entailment problem is that of the page on the [entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md), which names its source.
