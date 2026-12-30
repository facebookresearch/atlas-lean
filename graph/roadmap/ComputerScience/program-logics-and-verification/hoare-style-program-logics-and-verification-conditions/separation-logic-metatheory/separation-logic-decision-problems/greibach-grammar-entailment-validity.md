# The entailment problem of a binary Greibach grammar is valid exactly when every nonempty word is generated

Let $G$ be a binary Greibach grammar with start nonterminal $S$ and language $L(G)$.

**Theorem.** The [entailment problem of $G$](entailment-problem-of-a-greibach-grammar.md)

$$\hat 0 \not\approx \hat 1 * T(x, y, \hat 0, \hat 1) \;\vdash_{\mathcal{R}_G}\; S(x, y, \hat 0, \hat 1)$$

is valid if and only if every nonempty word over $\{0, 1\}$ belongs to $L(G)$.

When $s(\hat 0) \ne s(\hat 1)$, a structure $(s, h)$ encodes at
most one word, which is read off by following the second fields from $s(x)$ for as many steps as there are cells.

## Depends on

- [Entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md)

## Proof depends on

- [The predicates of a binary Greibach grammar describe the words derived from its nonterminals](greibach-grammar-predicates-describe-derived-words.md),
  for the heaps that satisfy each side
- [Heap segment encoding a binary word](heap-segment-encoding-a-binary-word.md),
  for a structure with $s(\hat 0) \ne s(\hat 1)$ that encodes a given nonempty word, which exists as there are infinitely many locations

## Expansion

A good expansion checks the statement against the proof of Theorem 6 of the source named on the page of the entailment problem, and
gives a page to the fact that a structure with $s(\hat 0) \ne s(\hat 1)$ encodes at most one word.

## Sources

The main result is derived here. The entailment problem is that of the page on the [entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md), which names its source.
