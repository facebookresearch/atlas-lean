# Positional merge answers proximity queries

Let a [positional index](positional-index.md) be given for a corpus of documents $1, \dots, N$, with the positions
$P_d(t)$ of each term $t$ in each document $d$, let $t_1$ and $t_2$ be terms, not necessarily distinct, and let
$m \ge 1$ be an integer. Consider the following procedure.

1. Intersect the document lists of the positional postings of $t_1$ and $t_2$ with the two-pointer merge of
   [Inverted index and sorted postings intersection](inverted-index-and-sorted-postings-intersection.md).
2. For each document $d$ of the resulting list, go through the positions $p$ of $P_d(t_1)$ in increasing order, keeping
   a window of the positions $q$ of $P_d(t_2)$ with $p - m \le q \le p + m$: before each $p$ is handled, append to the
   window, in increasing order, the not yet appended entries $q \le p + m$ of $P_d(t_2)$, then drop from its front the
   entries $q < p - m$.

Outputting, for each document $d$ and each position $p$ of $P_d(t_1)$, the triples $(d, p, q)$ for the entries $q$
of the window of $p$ lists exactly the triples $(d, p, q)$ with $p \in P_d(t_1)$, $q \in P_d(t_2)$ and
$\lvert p - q \rvert \le m$. Outputting each document $d$ for which some window is nonempty returns, in increasing
order, exactly the documents that [match the proximity query](proximity-query-match.md) $t_1 \mathbin{/m} t_2$.

## Depends on

- [Positional index](positional-index.md)
- [Document matching a proximity query](proximity-query-match.md)
- [Inverted index and sorted postings intersection](inverted-index-and-sorted-postings-intersection.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, authors' online edition, Section 2.4.2 (the method used for phrase queries also answers proximity queries $t_1 \mathbin{/k} t_2$ over a positional index), <https://nlp.stanford.edu/IR-book/html/htmledition/positional-indexes-1.html>.
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, Section 2.4.2, Figure 2.12 (an algorithm for proximity intersection of two positional postings lists) (not read; unverified).
