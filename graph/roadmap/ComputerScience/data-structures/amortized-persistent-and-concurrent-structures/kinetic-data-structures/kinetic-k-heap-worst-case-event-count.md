# Worst-case event counts of kinetic binary heaps and kinetic $k$-heaps

The maximum number of events processed by a kinetic binary heap with $n$ pairwise distinct linear elements, over all choices of the elements, of the start time and of the placement that is heap-ordered at the start time, is $\Theta(n \log n)$. More generally, for kinetic $k$-heaps this maximum is $\Theta(n \log n / \log k)$: there are constants $c, C > 0$ such that, for all integers $n \ge 2$ and $2 \le k \le n$, the maximum for a kinetic $k$-heap with $n$ elements lies between $c\, n \log n / \log k$ and $C\, n \log n / \log k$.

## Remarks

The source's claims beyond the statement above. If, at each node, only the event with the child that first overtakes it is kept in the event queue, an event of a kinetic $k$-heap with $n$ elements is processed in time $\Theta(k + \log n)$; the total time over the worst-case number of events is then smallest for $k = \Theta(\log n)$, where it is $\Theta(n \log^2 n / \log \log n)$ (Section 3).

## Depends on

- [Kinetic heap-ordered tree](kinetic-heap-ordered-tree.md): kinetic binary heaps and kinetic $k$-heaps.

## Proof depends on

- [The worst-case number of events of a kinetic heap-ordered tree is the size of its transitive closure](kinetic-heap-ordered-tree-maximum-event-count.md)

## Sources

- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6): Section 2, Corollary 4 (kinetic binary heaps); Section 3, the count $\Theta(n \log_{f(n)} n) = \Theta(n \log n / \log f(n))$ for a kinetic $f(n)$-heap, deduced from Theorem 3, and the processing time of the modified scheduling. Locators as in the authors' preprint dated 22 June 2002, [readable copy](https://pageperso.lis-lab.fr/~guilherme.fonseca/kh.pdf).
