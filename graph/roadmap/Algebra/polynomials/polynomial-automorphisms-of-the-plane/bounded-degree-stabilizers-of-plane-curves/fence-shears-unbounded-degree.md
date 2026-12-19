# Fence stabilizers contain shears of unbounded degree

**Lemma (Blanc–Stampfli, Theorem 1(i), §1, p. 2).** Let $k$ be a field and let $F\in k[x]$ be nonconstant and square-free. For every $P\in k[x]$, the polynomial automorphism $(x,y)\mapsto(x,y+P(x))$ preserves the curve $F(x)=0$ in $\mathbb A^2_k$. Consequently, the stabilizer of this curve has no uniform degree bound, where the degree of an automorphism is the maximum of the total degrees of its coordinate polynomials.

**Proof.** The map $(x,y)\mapsto(x,y+P(x))$ has polynomial inverse $(x,y)\mapsto(x,y-P(x))$. Its induced $k$-algebra automorphism of $k[x,y]$ fixes $x$, so it fixes $F(x)$ and preserves the ideal $(F(x))$. Thus it preserves the closed curve $F(x)=0$. For each integer $m\ge 1$, take $P(x)=x^m$. The coordinate polynomials $x$ and $y+x^m$ have total degrees $1$ and $m$, so the automorphism has degree $\max(1,m)=m$. These degrees are unbounded.

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md), for polynomial coordinate maps.

## Sources

- Jérémy Blanc and Immanuel Stampfli, [*Automorphisms of the plane preserving a curve*](https://doi.org/10.14231/AG-2015-009), *Algebraic Geometry* **2** (2015), no. 2, 193–213. [Author version](https://arxiv.org/pdf/1304.2549v2), §1, Theorem 1(i), p. 2.
