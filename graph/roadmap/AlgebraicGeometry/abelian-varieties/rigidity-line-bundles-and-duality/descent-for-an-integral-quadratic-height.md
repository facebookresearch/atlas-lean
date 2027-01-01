# Descent for an integral quadratic height

Let $M$ be an abelian group. Let $Q:M\to\mathbb Z_{\ge0}$ vanish exactly at zero and satisfy

$$
Q(x+y)+Q(x-y)=2Q(x)+2Q(y),\qquad Q(nx)=n^2Q(x)
$$

for all $x,y\in M$ and $n\in\mathbb Z$. Suppose that for one integer $b\ge3$ the quotient $M/bM$ is finite. Then every set $\{x:Q(x)\le H\}$ for a nonnegative integer $H$ is finite, and $M$ is a free abelian group of finite rank.

## Depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md).
- The subgroup $bM$ consists of the multiples $bx$ with $x\in M$. A free abelian group of finite rank is isomorphic to $\mathbb Z^r$ for a nonnegative integer $r$.

## Proof depends on

- The successive quotients $b^i M/b^{i+1}M$ are images of $M/bM$ by multiplication by $b^i$. An extension of two finite groups is finite.
- [Structure theorem for abelian groups with a finite generating set](../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md).
- Induction on the nonnegative integer $Q(x)$.

## Expansion

Check the height normalization in the polarized application against the sources. Choose $i$ with $b^{2i}>4H$ to separate points in a bounded set modulo $b^iM$. For generation take a representative of each class modulo $bM$ and descend above their largest height.

## Sources

- D. Mumford, *Abelian Varieties*, 1970, and J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry*, 1986, for the polarized setting. The descent uses only the displayed group and height hypotheses.
