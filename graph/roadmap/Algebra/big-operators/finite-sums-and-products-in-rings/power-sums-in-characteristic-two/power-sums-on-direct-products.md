# Power sums on direct products of finite rings

**Lemma (Khare–Tikaradze, equation (2.1), p. 4).** Let $R=\prod_{i=1}^{m} R_i$ be a product of $m\ge 1$ finite rings with identity, and let $\pi_i:R\to R_i$ be the projection onto the $i$th factor. For any integer $k\ge 1$ and every $1\le i\le m$,

$$\pi_i\left(\sum_{r\in R}r^k\right)=\frac{|R|}{|R_i|}\sum_{a\in R_i}a^k.$$

Here $|A|$ denotes the cardinality of a finite set $A$, and the integer factor on the right acts by repeated addition in $R_i$.

**Proof.** Powers are taken coordinatewise, so the $i$th coordinate of $r^k$ is the $k$th power of the $i$th coordinate of $r$. Each $a\in R_i$ occurs as that coordinate in exactly $|R|/|R_i|$ tuples: the other coordinates can be chosen independently. Grouping the projected summands by that coordinate gives the formula.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md)
- [Sum over a finite set](../../sums-and-products-over-finite-sets/sum.md)

## Sources

- Apoorva Khare and Akaki Tikaradze, [*A Carlitz–von Staudt type theorem for finite rings*](https://doi.org/10.1016/j.laa.2018.05.035), *Linear Algebra and its Applications* **568** (2019), 106–126. [4 June 2018 author manuscript](https://math.iisc.ac.in/~khare/papers/waring.pdf), §2, equation (2.1), p. 4.
