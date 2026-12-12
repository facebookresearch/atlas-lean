# Coefficient equations along a logarithmic Frobenius chain

Let $A$ have a [simple singularity](../simple-singularity-of-a-linear-system.md) at $0$, with $zA(z)=\sum_{k\ge0}A_kz^k$ for $|z|<\varepsilon$. Let $\alpha\in\mathbb C$ and, for $0\le s\le\ell$, let $u_s(z)=\sum_{j\ge m_s}u_{s,j}z^j$ be Laurent series convergent on $0<|z|<\varepsilon$ with integers $m_s$ and $u_{s,m_s}\ne0$; put $u_{-1}=0$, and $u_{s,j}=0$ for $j<m_s$. Suppose that for each $s$ the function

$$
w_s(z)=z^{\alpha}\sum_{k=0}^{s}\frac{(\log z)^k}{k!}\,u_{s-k}(z),
$$

with the principal branch, solves $w'=A(z)w$ on the slit disc $0<|z|<\varepsilon$, $z\notin(-\infty,0]$. Then for $0\le s\le\ell$:

- $u_{s-1,j}=0$ for every $j<m_s$, so that $m_{s-1}\ge m_s$ when $s\ge1$;
- for every $j\ge m_s$,

    $$
    (\alpha+j)\,u_{s,j}+u_{s-1,j}=\sum_{k=0}^{j-m_s}A_k\,u_{s,j-k}.
    $$

In the pinned Mathlib, `tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm` is the Cauchy product of two absolutely convergent series in a complete normed ring, here square matrices with the vector series as columns.

## Depends on

- [Simple singularity of a complex linear system](../simple-singularity-of-a-linear-system.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Laurent expansion on an annulus](../../cauchy-theory/laurent-expansion.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.4, (4.104)–(4.107) and the comparison after (4.107), pp. 135–136.
