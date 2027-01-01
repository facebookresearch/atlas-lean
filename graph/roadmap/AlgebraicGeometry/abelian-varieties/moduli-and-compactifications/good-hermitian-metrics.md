# Good hermitian metrics along a normal crossings divisor

Let $M$ be a complex manifold of dimension $n$, let $D$ be a normal crossings divisor, and let $\bar E$ be a holomorphic vector bundle of rank $r\ge 1$ on $M$. Let $h$ be a smooth positive-definite hermitian metric on $\bar E|_{M\setminus D}$, with the pairing linear in its first argument. The metric is good along $D$ if each point of $D$ has a coordinate polydisc $V$ as in the definition of a [good differential form](good-differential-forms.md) and a holomorphic frame $e_1,\ldots,e_r$ of $\bar E$ on $V$ satisfying the following conditions. Write $H_{ij}=h(e_i,e_j)$ on $V\setminus D$. There are a constant $C>0$ and a nonnegative integer $N$ such that for every $1\le i,j\le r$,

$$
\max\bigl\{|H_{ij}|,(\det H)^{-1}\bigr\}\le C\left(\prod_{a=1}^{k}\log(1/|z_a|)\right)^N
$$

throughout $V\setminus D$, where $z_1,\ldots,z_k$ are the coordinates cutting out $D\cap V$ by their product. In addition, each entry of $(\partial H)H^{-1}$ is a good differential form along $D\cap V$. Here $\partial H$ applies the $(1,0)$ part of the exterior derivative to each entry of $H$.

## Depends on

- [Good differential forms along a normal crossings divisor](good-differential-forms.md)

## Proof depends on

None.

## Sources

- J. I. Burgos Gil, J. Kramer and U. Kühn, "Arithmetic characteristic classes of automorphic vector bundles", Documenta Mathematica (2005), arXiv:math/0502085v1, §3.4, Definition 3.25, p. 63 of the arXiv version.
