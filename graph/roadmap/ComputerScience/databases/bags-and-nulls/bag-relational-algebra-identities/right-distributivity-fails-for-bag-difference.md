# When bag difference fails to distribute over bag union

Let $A$ be a set of attributes, $D$ a set of values and $U\subseteq A$ a finite schema.
A tuple in $\operatorname{Tup}(U)$ is a partial assignment of values in $D$ to attributes
in $A$ defined exactly on $U$. A bag relation on $U$ assigns a natural number to each
such tuple and is nonzero on only finitely many tuples. Neither $A$ nor $D$ needs to be finite.

Bag union adds multiplicities. Bag difference subtracts them with a lower bound of zero.
Thus for bags $R,S$ and a tuple $t$,

$$
(R\cup S)(t)=R(t)+S(t),\qquad
(R-S)(t)=\max\{R(t)-S(t),0\}.
$$

There exist bag relations $R,S,T$ on $U$ for which

$$
(R\cup S)-T\ne (R-T)\cup(S-T)
$$

if and only if $\operatorname{Tup}(U)$ is nonempty. The empty schema admits the empty tuple
even when $D$ is empty. A nonempty schema admits no tuple when $D$ is empty.

## Depends on

- [Bag relations and bag relational algebra](../bag-relations-and-bag-relational-algebra.md)
- [Bag difference and duplicate elimination](bag-difference-and-duplicate-elimination.md)

## Proof depends on

- [Functions of finite support](../../../../SetTheory/finitely-supported-functions/functions-of-finite-support/the-construction-in-detail.md)
- [Pointwise addition of finitely supported functions](../../../../SetTheory/finitely-supported-functions/pointwise-addition-of-finitely-supported-functio/the-statement-in-detail.md)

## Sources

The references give the definitions of the operations. The criterion is derived here.

- F. Geerts and A. Poggi, *On database query languages for $K$-relations*, Journal of Applied Logic
  8(2), 2010, pp. 173-185, <https://doi.org/10.1016/j.jal.2009.09.001> (author manuscript,
  <https://adrem.uantwerpen.be/bibrem/pubs/GeertsA.pdf>: §3.1.1-3.1.2, Example 3, pp. 5-7,
  defining bag difference via truncated subtraction on $\mathcal{K}_{\mathbb{N}}$).
- M. Console, P. Guagliardo and L. Libkin, *Fragments of Bag Relational Algebra: Expressiveness and
  Certain Answers*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs vol. 127,
  Article 8, pp. 8:1-8:16, 2019, <https://doi.org/10.4230/LIPIcs.ICDT.2019.8>,
  <https://drops.dagstuhl.de/storage/00lipics/lipics-vol127-icdt2019/LIPIcs.ICDT.2019.8/LIPIcs.ICDT.2019.8.pdf>:
  §2, p. 8:5 (definitions of additive bag union and truncated bag difference).
