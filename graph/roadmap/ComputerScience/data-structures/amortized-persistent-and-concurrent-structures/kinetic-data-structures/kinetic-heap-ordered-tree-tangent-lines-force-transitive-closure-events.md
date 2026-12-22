# Tangent lines to a parabola force $\Phi(K)$ events in a kinetic heap-ordered tree

Let $K$ be a finite rooted tree with $n$ nodes, and let $\Phi(K)$ be the number of pairs $(u, v)$ of its nodes with $u$ a proper ancestor of $v$. Take as elements $n$ distinct lines tangent to the parabola $y = t^2$, that is $f_i(t) = 2 s_i t - s_i^2$ for pairwise distinct real numbers $s_1, \dots, s_n$. Then there is a time $T$ such that, for every start time $t_0 < T$ and every placement of these elements on $K$ that is heap-ordered at $t_0$, the kinetic heap-ordered tree processes at least $\Phi(K)$ events after $t_0$.

## Depends on

- [Kinetic heap-ordered tree](kinetic-heap-ordered-tree.md)

## Proof depends on

None.

## Sources

- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6): Section 2, Lemma 1 and its proof (lines tangent to $y = t^2$ with a sufficiently small start time; each element reaches the root, and each event raises one element by one level). Locators as in the authors' preprint dated 22 June 2002, [readable copy](https://pageperso.lis-lab.fr/~guilherme.fonseca/kh.pdf).
