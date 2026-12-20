# Document matching a phrase query

Let $d = (w_1, \dots, w_L)$ be a document, a finite sequence of terms whose tokens sit at positions $1, \dots, L$, and
let $t_1 t_2 \cdots t_k$, with $k \ge 1$, be a phrase query: a nonempty finite sequence of terms, not necessarily
distinct. The document $d$ matches the phrase query if there is a position $p$ with $1 \le p$, $p + k - 1 \le L$ and
$w_{p+i-1} = t_i$ for every $i = 1, \dots, k$: the terms of the query occur in $d$ consecutively and in the order of
the query. A term that occurs several times in the query must occur at each of its offsets.

## Depends on

- [Term List Collection](../../information-retrieval-and-ranking/term-list-collection/term-list-collection.md): documents as term lists with order and repetition; positions here count from 1, one more than the list index there.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, authors' online edition, Section 2.4.2, worked example on satisfying phrase queries (the query "to be or not to be": an occurrence of *be* one token after an occurrence of *to*, and a further occurrence of each four tokens after the first), <https://nlp.stanford.edu/IR-book/html/htmledition/positional-indexes-1.html>.
