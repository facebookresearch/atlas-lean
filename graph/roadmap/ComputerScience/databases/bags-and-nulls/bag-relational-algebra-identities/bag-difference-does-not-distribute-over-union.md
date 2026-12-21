# Bag difference does not distribute over bag union

This node holds the remaining open part of the bag-semantics relational algebra identity
expansion: the failure of right-distributivity of
[bag difference](bag-difference-and-duplicate-elimination.md) over
[bag union](../bag-relations-and-bag-relational-algebra.md), namely that on any finite schema $U$
with $\operatorname{Tup}(U)$ nonempty, there exist bag relations $R, S, T$ on $U$ such that
$(R \cup S) - T \ne (R - T) \cup (S - T)$.

## Expansion

To make this node a ready theorem page, attach a settling source read first-hand that states this
failure directly (with an exact locator) or a Lean proof over bag relations with bag difference,
state the non-distributivity theorem with its exact nonemptiness condition, record
`"kind": "theorem"`, remove `## Expansion`, and clear `not_ready`.

## Depends on

- [Bag relations and bag relational algebra](../bag-relations-and-bag-relational-algebra.md)
- [Bag difference and duplicate elimination](bag-difference-and-duplicate-elimination.md)

## Sources

- F. Geerts and A. Poggi, *On database query languages for $K$-relations*, Journal of Applied Logic
  8(2), 2010, pp. 173-185, <https://doi.org/10.1016/j.jal.2009.09.001> (author manuscript,
  <https://adrem.uantwerpen.be/bibrem/pubs/GeertsA.pdf>: §3.1.1-3.1.2, Example 3, pp. 5-7,
  defining bag difference via truncated subtraction on $\mathcal{K}_{\mathbb{N}}$).
- M. Console, P. Guagliardo and L. Libkin, *Fragments of Bag Relational Algebra: Expressiveness and
  Certain Answers*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs vol. 127,
  Article 8, pp. 8:1-8:16, 2019, <https://doi.org/10.4230/LIPIcs.ICDT.2019.8>,
  <https://drops.dagstuhl.de/storage/00lipics/lipics-vol127-icdt2019/LIPIcs.ICDT.2019.8/LIPIcs.ICDT.2019.8.pdf>:
  §2, p. 8:5 (definitions of additive bag union and truncated bag difference).
