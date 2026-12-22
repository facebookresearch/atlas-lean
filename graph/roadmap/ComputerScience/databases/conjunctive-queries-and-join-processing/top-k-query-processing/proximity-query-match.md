# Document matching a proximity query

Let $d = (w_1, \dots, w_L)$ be a document, a finite sequence of terms whose tokens sit at positions $1, \dots, L$, let
$t_1$ and $t_2$ be terms and let $m \ge 1$ be an integer. The document $d$ matches the proximity query
$t_1 \mathbin{/m} t_2$ if there are positions $p$ and $q$ with $w_p = t_1$, $w_q = t_2$ and $\lvert p - q \rvert \le m$:
some occurrence of $t_1$ and some occurrence of $t_2$ are at most $m$ positions apart, in either order. When
$t_1 = t_2$ the choice $p = q$ is allowed, so $d$ then matches exactly when $t_1$ occurs in $d$.

## Depends on

- [Term List Collection](../../information-retrieval-and-ranking/term-list-collection/term-list-collection.md): documents as term lists with order and repetition; positions here count from 1, one more than the list index there.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, authors' online edition, Section 2.4.2 (proximity queries $t_1 \mathbin{/k} t_2$, read as $t_1$ within $k$ words of $t_2$ on either side, with the example query employment /3 place), <https://nlp.stanford.edu/IR-book/html/htmledition/positional-indexes-1.html>.
