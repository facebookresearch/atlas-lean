# Descendant differentials on the deformed and limiting $r$-Airy curves

Let $r\ge 3$ be an integer. For $\epsilon\in\mathbb C$ consider the functions and bidifferential on $\mathbb P^1$ given by

$$
x_\epsilon(z)=z^r-r\epsilon z,\qquad y(z)=z,\qquad B(z,w)=\frac{dz\,dw}{(z-w)^2}.
$$

Write $\omega^\epsilon_{g,n}$ for the Eynard–Orantin differentials for $\epsilon\ne 0$ and for the Bouchard–Eynard differentials at $\epsilon=0$. Use the kernel with numerator $\tfrac12\int_{\sigma(z)}^z B(z_1,w)$ at a simple branch with local involution $\sigma$. For $0\le a\le r-2$ and $k\ge 0$ set

$$
\xi^a_\epsilon(z)=-\frac{z^{r-2-a}}{z^{r-1}-\epsilon},\qquad
 d\xi_\epsilon^{k,a}(z)=d\left[\left(\frac{1}{r(z^{r-1}-\epsilon)}\frac{d}{dz}\right)^k\xi^a_\epsilon(z)\right].
$$

**Theorem.** For all integers $g\ge 0$, $n\ge 1$, $2g-2+n>0$, the following identity holds, including at $\epsilon=0$:

$$
\omega^\epsilon_{g,n}(z_1,\ldots,z_n)=(-r)^{g-1}
\sum_{\mathbf a,\mathbf k}
\left(\int_{\overline{\mathcal M}_{g,n}}
\widetilde W^{r,\epsilon}_{g,n}(v_{a_1},\ldots,v_{a_n})\prod_{i=1}^n\psi_i^{k_i}\right)
\prod_{i=1}^n d\xi_\epsilon^{k_i,a_i}(z_i).
$$

The sum uses the ranges above in each position; $\widetilde W^{r,\epsilon}$ is the shift by $r\epsilon v_1$. The differentials have limit $\omega^0_{g,n}$ as $\epsilon\to 0$, with the unshifted Witten class in the formula.

## Depends on

- [Semisimple reconstruction of the $v_1$ shift](semisimple-shift.md)
- [Normalized $r$-spin descendants](descendants.md)
- [Eynard–Orantin topological recursion](../../hurwitz-and-topological-recursion/eynard-orantin-topological-recursion.md)
- [Bouchard–Eynard recursion on the $r$-Airy curve](airy-recursion.md)

## Proof depends on

- [Semisimple reconstruction of the $v_1$ shift](semisimple-shift.md)
- [The correspondence between semisimple field theories and topological recursion](../../cohfts-and-frobenius-manifolds/semisimple-cohft-and-topological-recursion-equivalence.md)
- [Bouchard–Eynard recursion on the $r$-Airy curve](airy-recursion.md)

## Expansion

Separate the spectral curve's translation and $R$-matrix, the auxiliary differentials in the flat basis, and the limit theorem for the collision of the ramification points of $x_\epsilon$.

## Sources

- [S. Charbonnier, N. K. Chidambaram, E. Garcia-Failde and A. Giacchetto, *Shifted Witten classes and topological recursion* (arXiv:2203.16523v2, §2.3, (2.32)–(2.35); Theorem 4.4, (4.17)–(4.19); Lemma 4.5; Proposition 5.1 and Theorem 5.4, (5.9)–(5.12))][charbonnier2024shifted].

[charbonnier2024shifted]: https://arxiv.org/abs/2203.16523v2
