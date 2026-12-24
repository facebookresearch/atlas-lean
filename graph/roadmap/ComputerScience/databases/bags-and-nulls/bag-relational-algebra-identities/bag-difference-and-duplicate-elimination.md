# Bag difference and duplicate elimination

Let $A$ be a type of attributes, $D$ a type of values, and $U$ a finite set of attributes. Recall
from [bag relations and bag relational algebra](../bag-relations-and-bag-relational-algebra.md) that a
bag relation on $U$ is a function $r : \operatorname{Tup}(U) \to \mathbb{N}$ with finite support
$\operatorname{supp}(r) = \{t \in \operatorname{Tup}(U) : r(t) \ne 0\}$, where
$\operatorname{Tup}(U)$ is the type of tuples defined exactly on $U$. Neither $A$ nor $D$ needs to
be finite.

- **Bag difference.** For two bag relations $r$ and $s$ on the same schema $U$, their bag
  difference $r - s$ is the bag relation on $U$ whose multiplicity at each tuple
  $t \in \operatorname{Tup}(U)$ is the truncated subtraction (monus) of natural numbers:

    $$(r - s)(t) = r(t) \dot{-} s(t) = \begin{cases} r(t) - s(t) & \text{if } r(t) > s(t), \\ 0 & \text{if } r(t) \le s(t). \end{cases}$$

  Its support satisfies $\operatorname{supp}(r - s) \subseteq \operatorname{supp}(r)$, hence is
  finite.
- **Duplicate elimination.** For a bag relation $r$ on $U$, its duplicate elimination $\delta(r)$
  is the bag relation on $U$ whose multiplicity at each tuple $t \in \operatorname{Tup}(U)$ is

    $$\delta(r)(t) = \min(r(t), 1) = \begin{cases} 1 & \text{if } r(t) \ge 1, \\ 0 & \text{if } r(t) = 0. \end{cases}$$

  Its support equals $\operatorname{supp}(r)$, hence is finite.

## Depends on

- [Bag relations and bag relational algebra](../bag-relations-and-bag-relational-algebra.md)

## Sources

- F. Geerts and A. Poggi, *On database query languages for $K$-relations*, Journal of Applied Logic
  8(2), 2010, pp. 173-185, <https://doi.org/10.1016/j.jal.2009.09.001> (author manuscript,
  <https://adrem.uantwerpen.be/bibrem/pubs/GeertsA.pdf>: §3.1.1 Definition 1 and Example 3,
  pp. 5-6, for monus on $\mathcal{K}_{\mathbb{N}}$ as truncated subtraction; §3.1.2, p. 7, for
  difference on $K$-relations; §3.2.1 Example 5 and constant annotations, pp. 7-8, for $\delta_1$
  on $\mathcal{K}_{\mathbb{N}}$-relations).
- M. Console, P. Guagliardo and L. Libkin, *Fragments of Bag Relational Algebra: Expressiveness and
  Certain Answers*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs vol. 127,
  Article 8, pp. 8:1-8:16, 2019, <https://doi.org/10.4230/LIPIcs.ICDT.2019.8>,
  <https://drops.dagstuhl.de/storage/00lipics/lipics-vol127-icdt2019/LIPIcs.ICDT.2019.8/LIPIcs.ICDT.2019.8.pdf>:
  §2, p. 8:5 (definitions of bag difference $e - e'$ and duplicate elimination $\varepsilon(e)$).
- E. V. Kostylev, *IN3020&4020: Database Systems (2026), Part 1: Query Processing, Lectures 7.2,
  8: Relational Algebra for SQL*, University of Oslo, lecture slides (9 and 11 February 2026),
  <https://www.uio.no/studier/emner/matnat/ifi/IN3020/v26/lecture_slides/in3020_lecture_7to8.pdf>:
  slides 15 and 21 (bag difference by truncated subtraction and duplicate elimination $\delta$).
