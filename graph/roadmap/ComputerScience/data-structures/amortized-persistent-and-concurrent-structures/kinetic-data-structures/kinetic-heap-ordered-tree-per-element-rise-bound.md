# An element of a kinetic heap-ordered tree rises at most once per slower ancestor

Let $K$ be a kinetic heap-ordered tree on a finite rooted tree, whose elements are pairwise distinct linear functions of time. For a time $t \ge t_0$, let $K_t$ be the placement in effect at time $t$, after every event at time $t$ has been processed. For an element $f$, let $\Phi'_{\uparrow}(K_t, f)$ be the number of elements placed, in $K_t$, at proper ancestors of the node of $f$ whose slope is less than the slope of $f$. Then, at times later than $t$, the element $f$ moves up one level towards the root at most $\Phi'_{\uparrow}(K_t, f)$ times.

## Depends on

- [Kinetic heap-ordered tree](kinetic-heap-ordered-tree.md)

## Proof depends on

None.

## Sources

- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6): Section 2, the definition of $\Phi'_{\uparrow}(K_t, f)$ and Theorem 5 with its proof. Locators as in the authors' preprint dated 22 June 2002, [readable copy](https://pageperso.lis-lab.fr/~guilherme.fonseca/kh.pdf).
