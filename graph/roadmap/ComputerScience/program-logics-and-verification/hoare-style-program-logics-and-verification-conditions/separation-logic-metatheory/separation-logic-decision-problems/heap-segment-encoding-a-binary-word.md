# Heap segment encoding a binary word

Let the record size be $\kappa = 2$, let $x$, $y$, $\hat 0$, $\hat 1$ be distinct variables, and let $(s, h)$ be a structure in the sense of
[Progressing, connected and established entailment problems](progressing-connected-established-entailment.md) whose store $s$ is defined on
these four variables. Let $w = a_1 \cdots a_m$ be a word over $\{0, 1\}$ with $m \ge 1$.

The structure $(s, h)$ **encodes $w$ from $x$ to $y$** if there are locations $\ell_1, \dots, \ell_{m+1}$, none of them the location of
$\bot$, such that

- $\ell_1 = s(x)$ and $\ell_{m+1} = s(y)$;
- $\ell_1, \dots, \ell_m$ are pairwise distinct, and $h$ is defined exactly on $\{\ell_1, \dots, \ell_m\}$;
- $h(\ell_i) = (s(\hat a_i), \ell_{i+1})$ for $1 \le i \le m$, where $\hat a_i$ is $\hat 0$ if $a_i = 0$ and $\hat 1$ if $a_i = 1$.

So $h$ is a linked list with one cell for each letter of $w$, whose first field points to the location that stands for the letter and whose
second field points to the next cell, the last one to $s(y)$. The location $s(y)$ may itself be one of $\ell_1, \dots, \ell_m$, and
$s(\hat 0) = s(\hat 1)$ is allowed.

## Depends on

- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md)

## Expansion

A good expansion checks the definition against the way in which the proof of Theorem 6 of the source named on the page of the
entailment problem encodes words by heaps, and gives a page to the composition of two segments that meet at one location.

## Sources

The definition is derived here, for the lists of cells that the predicates of the [entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md) describe; that page names the source of the
reduction.
