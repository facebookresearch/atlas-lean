# Power-sum vanishing when the Jacobson radical has dimension at least two

**Lemma (Khare–Tikaradze, proof of Proposition 2.5, pp. 5–6).** Let $R$ be a finite ring with identity of characteristic two, and let $J$ be its Jacobson radical. If $\dim_{\mathbb F_2}J\ge 2$, then $\sum_{r\in R}r^k=0$ for every integer $k\ge 1$.

**Proof.** Let $d$ be the least positive integer with $J^d=0$. Then $d\ge 2$ and $I=J^{d-1}$ is a nonzero ideal with $IJ=JI=0$, so $I^2=0$. If $\dim_{\mathbb F_2}I\ge 2$, the square-zero ideal criterion applies.

Otherwise $I$ is one-dimensional. Choose representatives $C$ for the additive cosets of $J$ in $R$ and $B$ for the additive cosets of $I$ in $J$. Every element of $R$ has a unique expression $c+b+y$ with $c\in C$, $b\in B$, and $y\in I$. In the sum of $(c+b+y)^k$ over $y\in I$, terms containing at least two copies of $y$ vanish, and the term independent of $y$ occurs $|I|=2$ times. In each term containing one $y$, the identities $JI=IJ=0$ give $(c+b)^j y(c+b)^{k-1-j}=c^j y c^{k-1-j}$ for $0\le j<k$. The sum over $y$ therefore does not depend on $b$. Since $|B|=|J|/|I|$ is even, the sum over $b$ vanishes for each $c$.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md)
- [Sum over a finite set](../../sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [The Jacobson radical of an Artinian ring is nilpotent](../../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-jacobson-radical-nilpotent.md), in the noncommutative version for left Artinian rings; every finite ring is left Artinian.
- [Square-zero ideal criterion for power-sum vanishing in characteristic two](square-zero-ideal-power-sum-vanishing.md)

## Sources

- Apoorva Khare and Akaki Tikaradze, [*A Carlitz–von Staudt type theorem for finite rings*](https://doi.org/10.1016/j.laa.2018.05.035), *Linear Algebra and its Applications* **568** (2019), 106–126. [4 June 2018 author manuscript](https://math.iisc.ac.in/~khare/papers/waring.pdf), §2, proof of Proposition 2.5, pp. 5–6, in the case $\dim_{\mathbb F_2}J\ge 2$.
