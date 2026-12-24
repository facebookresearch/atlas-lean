# Leading homogeneous pair after prepending a normalized shear

**Lemma (Drensky–Yu, proof of Proposition 1.2, pp. 5–6).** Let $K$ be a field. Write automorphisms of $K[x,y]$ as pairs of generator images and compose them by $(\sigma\circ\tau)(w)=\sigma(\tau(w))$ for $w\in K[x,y]$. For a pair of polynomials, let $H_d$ take the homogeneous part of total degree $d$ in each entry, allowing either part to be zero. Suppose an automorphism $\psi=(f,g)$ has maximum total degree $m\ge 2$ and

$$
H_m(\psi)=(x+a'y)^m(d_1,d_2),
$$

where $a',d_1,d_2\in K$ and $(d_1,d_2)\ne(0,0)$. Let $\beta=(x+h(y),y)$, where $h(y)\in y^2K[y]$ has degree $n$ and leading coefficient $h_n\ne 0$. For $a\in K$ let $\alpha=(y,x+ay)$. Then $\beta\circ\psi$ and $\alpha\circ\beta\circ\psi$ both have maximum total degree $mn$, with

$$
\begin{aligned}
H_{mn}(\beta\circ\psi)&=h_n^m y^{mn}(d_1,d_2),\\
H_{mn}(\alpha\circ\beta\circ\psi)&=h_n^m(x+ay)^{mn}(d_1,d_2).
\end{aligned}
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- Vesselin Drensky and Jie-Tai Yu, [*Automorphisms of polynomial algebras and Dirichlet series*](https://arxiv.org/pdf/0806.0681v2), arXiv:0806.0681v2 (27 June 2008), §1, proof of Proposition 1.2, pp. 5–6, the induction step for the leading homogeneous components. Published in *Journal of Algebra* 321 (2009), 292–302.
