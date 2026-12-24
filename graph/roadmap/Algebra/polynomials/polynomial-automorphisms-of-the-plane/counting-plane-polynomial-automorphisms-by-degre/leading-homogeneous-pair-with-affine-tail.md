# Leading homogeneous pair for a shear with an affine tail

**Lemma (Drensky–Yu, proof of Proposition 1.2, p. 5).** Let $K$ be a field. Write automorphisms of $K[x,y]$ as pairs of generator images and compose them by $(\sigma\circ\tau)(w)=\sigma(\tau(w))$ for $w\in K[x,y]$. Let $\lambda=(u_1x+v_1y+c_1,u_2x+v_2y+c_2)$, where all coefficients lie in $K$ and $u_1v_2-u_2v_1\ne 0$. For a polynomial $h(y)\in y^2K[y]$ with degree $n$ and leading coefficient $h_n\ne 0$, set $\beta=(x+h(y),y)$. For $a\in K$ let $\alpha=(y,x+ay)$.

Write $H_d$ for the operation of taking the homogeneous part of total degree $d$ in each entry of a pair, allowing either part to be zero. The pairs $\beta\circ\lambda$ and $\alpha\circ\beta\circ\lambda$ both have maximum total degree $n$, and

$$
\begin{aligned}
H_n(\beta\circ\lambda)&=h_ny^n(u_1,u_2),\\
H_n(\alpha\circ\beta\circ\lambda)&=h_n(x+ay)^n(u_1,u_2).
\end{aligned}
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- Vesselin Drensky and Jie-Tai Yu, [*Automorphisms of polynomial algebras and Dirichlet series*](https://arxiv.org/pdf/0806.0681v2), arXiv:0806.0681v2 (27 June 2008), §1, proof of Proposition 1.2, p. 5, the leading homogeneous components for an affine tail. Published in *Journal of Algebra* 321 (2009), 292–302.
