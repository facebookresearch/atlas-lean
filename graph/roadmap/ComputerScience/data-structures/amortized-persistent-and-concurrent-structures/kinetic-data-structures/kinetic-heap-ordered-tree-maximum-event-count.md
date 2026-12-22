# The worst-case number of events of a kinetic heap-ordered tree is the size of its transitive closure

Let $K$ be a finite rooted tree, and let $\Phi(K)$ be the number of pairs $(u, v)$ of its nodes with $u$ a proper ancestor of $v$, which is also the sum of the depths of its nodes. The maximum number of events processed by a kinetic heap-ordered tree on $K$, over all choices of pairwise distinct linear elements, of the start time and of the placement that is heap-ordered at the start time, is exactly $\Phi(K)$.

## Remarks

The source's claims beyond the statement above. Its analysis stays valid when the elements form a family of pseudo-lines (Section 4). It leaves two questions open as of its publication in 2003 (Section 4): the number of events under insertions, deletions and changes of flight plan, where for $n$ insertions and $n$ deletions starting from an empty heap it cites an upper bound of $O(n\sqrt{n \log n})$ from its reference [2], by Basch, Guibas and Ramkumar, and knows only an $\Omega(n \log n)$ lower bound; and the number of events when the elements are non-linear functions of time, for which it reports no result.

## Depends on

- [Kinetic heap-ordered tree](kinetic-heap-ordered-tree.md)

## Proof depends on

- [Tangent lines to a parabola force $\Phi(K)$ events in a kinetic heap-ordered tree](kinetic-heap-ordered-tree-tangent-lines-force-transitive-closure-events.md): the lower bound.
- [A slope-inversion potential bounds the remaining events of a kinetic heap-ordered tree](kinetic-heap-ordered-tree-slope-inversion-potential.md): the upper bound, from $\Phi'(K_{t_0}) \le \Phi(K)$.

## Sources

- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6): Section 2, Theorem 3, from Lemma 1 and Lemma 2; Section 4 for the pseudo-line remark and the open questions. Locators as in the authors' preprint dated 22 June 2002, [readable copy](https://pageperso.lis-lab.fr/~guilherme.fonseca/kh.pdf).
