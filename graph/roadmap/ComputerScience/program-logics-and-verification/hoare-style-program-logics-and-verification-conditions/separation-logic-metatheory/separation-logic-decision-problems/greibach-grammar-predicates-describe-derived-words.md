# The predicates of a binary Greibach grammar describe the words derived from its nonterminals

Let $G$ be a binary Greibach grammar, $\mathcal{R}_G$ the set of inductive definitions of its
[entailment problem](entailment-problem-of-a-greibach-grammar.md), and $(s, h)$ a structure whose store is defined on $x$, $y$, $\hat 0$ and
$\hat 1$.

**Theorem.**

1. For a nonterminal $A$ of $G$ with a predicate in $\mathcal{R}_G$, $(s, h) \models_{\mathcal{R}_G} A(x, y, \hat 0, \hat 1)$ if and only if
   $(s, h)$ [encodes](heap-segment-encoding-a-binary-word.md) from $x$ to $y$ some word $w \in \{0, 1\}^*$ that $G$ derives from $A$.
2. $(s, h) \models_{\mathcal{R}_G} T(x, y, \hat 0, \hat 1)$ if and only if $(s, h)$ encodes some nonempty word $w \in \{0, 1\}^*$ from $x$ to
   $y$.

## Depends on

- [Entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md)
- [Heap segment encoding a binary word](heap-segment-encoding-a-binary-word.md)

## Proof depends on

None.

## Expansion

A good expansion checks the statement against the proof of Theorem 6 of the source named on the page of the entailment problem, and
gives a page to the composition of segments: a heap encodes $uv$ from one location to another exactly when it splits into disjoint heaps
that encode $u$ and $v$ and meet at one location.

## Sources

The main result is derived here. The entailment problem is that of the page on the [entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md), which names its source.
