# A slope-inversion potential bounds the remaining events of a kinetic heap-ordered tree

Let $K$ be a kinetic heap-ordered tree on a finite rooted tree with $n$ nodes, whose elements are pairwise distinct linear functions of time, and let $\Phi(K)$ be the number of pairs $(u, v)$ of nodes with $u$ a proper ancestor of $v$. For a time $t \ge t_0$, let $K_t$ be the placement in effect at time $t$, after every event at time $t$ has been processed, and let $\Phi'(K_t)$ be the number of pairs $(f, g)$ of elements such that, in $K_t$, the node of $g$ is a proper descendant of the node of $f$ and the slope of $g$ is greater than the slope of $f$, so that $g$ exceeds $f$ from some time on. Then:

- $0 \le \Phi'(K_t) \le \Phi(K)$;
- each event lowers $\Phi'$ by at least $1$: for each exchange, the value of $\Phi'$ for the placement just after it is at most the value for the placement just before it, minus $1$;
- the number of events processed at times later than $t$ is at most $\Phi'(K_t)$.

## Depends on

- [Kinetic heap-ordered tree](kinetic-heap-ordered-tree.md)

## Proof depends on

None.

## Sources

- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6): Section 2, the definition of $\Phi'(K_t)$ as a sum over the elements of their faster descendants, the bound $\Phi'(K) \le \Phi(K)$, and Lemma 2 with its proof (each event decreases $\Phi'$ by at least one). Locators as in the authors' preprint dated 22 June 2002, [readable copy](https://pageperso.lis-lab.fr/~guilherme.fonseca/kh.pdf).
