# Heap predicates and Greibach derivation trees

Let $G$ be a [binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md) with start
nonterminal $S$. Each production has the form $A\to a A_1\cdots A_k$ with $a\in\{0,1\}$ and
$k\ge 0$. There are no empty productions. Write $A\Rightarrow_G^* w$ when finitely many
rewrites using these productions take the single nonterminal $A$ to the terminal word $w$.

Let $\mathcal R_G$ be the inductive rules of the [entailment problem](entailment-problem-of-a-greibach-grammar.md),
with the [least predicate interpretation](progressing-connected-established-entailment.md) and
two fields per heap cell. Fix distinct variables $x,y,\hat 0,\hat 1$ and a structure $(s,h)$
whose store is defined on them. Write $E(w)$ when $(s,h)$ [encodes the binary word](heap-segment-encoding-a-binary-word.md)
$w$ from $x$ to $y$, using the whole heap.

For each nonterminal $A$ that is $S$ or occurs in a production, and for the additional predicate
$T$ of $\mathcal R_G$, the following equivalences hold:

$$
(s,h)\models_{\mathcal R_G} A(x,y,\hat 0,\hat 1)
\quad\Longleftrightarrow\quad
\exists w\in\{0,1\}^+\; (A\Rightarrow_G^* w\ \land\ E(w)).
$$

$$
(s,h)\models_{\mathcal R_G} T(x,y,\hat 0,\hat 1)
\quad\Longleftrightarrow\quad
\exists w\in\{0,1\}^+\; E(w).
$$

Here $\{0,1\}^+$ consists of the nonempty binary words. No uniqueness of the encoded word
is required: $s(\hat 0)=s(\hat 1)$ is allowed. The endpoint $s(y)$ may be allocated in $h$.

## Depends on

- [Entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md)
- [Heap segment encoding a binary word](heap-segment-encoding-a-binary-word.md)
- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md), for satisfaction of inductive predicates.
- [Derivation in an unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md), for finite rewriting with only the productions of $G$.

## Proof depends on

- [Decomposing a nonempty heap word at an interior cut](decomposing-a-nonempty-heap-word-at-an-interior-cut.md)
- [Concatenating derivations](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/derives-append.md)

## Expansion

Separate the passage between finite rewrites and ordered derivation trees from the matching
of each production with its points-to cell and its ordered child heaps.

## Sources

The theorem is derived here. The [entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md)
supplies the rules and names the source of the reduction (not read; unverified).
