# Pairwise connectivity requirement

Let $V$ be a finite set and let $r_{ab} \ge 0$ be an integer for each ordered pair of elements $a, b \in V$. The *pairwise connectivity requirement* of these demands is the function $f : 2^V \to \mathbb{Z}$ given by

$$
f(S) = \max \{ r_{ab} : a \in S,\; b \notin S \},
$$

where the maximum is read as $0$ when there is no such pair, that is, when $S = \emptyset$ or $S = V$. The demands need not be symmetric, and the values $r_{aa}$ play no role.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, <https://www.designofapproxalgs.com/book.pdf>, §11.3, the integer program (p. 297) and Lemma 11.20 (p. 298), for one demand $r_{ij}$ on each pair $i \ne j$ of vertices of an undirected graph (not read; unverified)
