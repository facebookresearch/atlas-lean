# Collision probability of binary subset-sum hashing

Let $G$ be a finite abelian group written additively, let $m\ge 1$, and choose $g_1,\ldots,g_m$ independently and uniformly in $G$. For a binary selector $r\in\{0,1\}^m$, let $H_g(r)=\sum_{i:r_i=1}g_i$, with an empty sum equal to zero. For every pair of distinct selectors $r,r'$ fixed before the group elements are chosen,

$$
\Pr_g[H_g(r)=H_g(r')]=1/|G|.
$$

Thus the random subset-sum map has the collision probability of a universal hash family; the probability is over the key $g$, not over the two inputs.

## Depends on

- [Bounded universal hash functions](../../../hash-functions/bounded-universal-hash-functions.md)

## Proof depends on

None.

## Sources

- O. Regev, [“On lattices, learning with errors, random linear codes, and cryptography”](https://arxiv.org/abs/2401.03703v1), *Journal of the ACM* 56(6), Article 34 (2009), §5, proof of Claim 5.3, collision calculation for distinct binary vectors.
