# Bouchard–Eynard recursion on the $r$-Airy curve

For an integer $r\ge 2$ use the coordinate $z$ on $\mathbb P^1$ and set

$$
x(z)=z^r,\qquad y(z)=z,\qquad
\omega_{0,1}=y\,dx,\qquad \omega_{0,2}(z,w)=\frac{dz\,dw}{(z-w)^2}.
$$

At $0$ take $\sigma(z)=e^{2\pi i/r}z$. In expressions involving $\sigma^j(z)$, pull differentials back to the $z$ coordinate. In particular $\sigma^r(z)=z$.

For integers $g\ge 0$, $n\ge 1$ with $2g-2+n>0$, define $\omega_{g,n}$ by the local residue

$$
\omega_{g,n}(z_1,\ldots,z_n)=\operatorname{Res}_{z=0}
\sum_{\varnothing\ne I\subseteq\{1,\ldots,r-1\}}
\frac{(-1)^{|I|+1}\int_{\infty}^{z}\omega_{0,2}(z_1,w)}
{\prod_{j\in I}\bigl(\omega_{0,1}(z)-\omega_{0,1}(\sigma^j(z))\bigr)}
\;\mathcal P_{g,n}(I).
$$

Here $\mathcal P_{g,n}(I)$ is the sum over set partitions $\mathcal J$ of $I\cup\{r\}$. For each block $J\in\mathcal J$ choose a subset $N_J$ of $\{2,\ldots,n\}$ and an integer $g_J\ge 0$. Sum over all choices with the $N_J$ disjoint and covering $\{2,\ldots,n\}$ (empty subsets allowed) and $\sum_J g_J=g+|\mathcal J|-|I|-1$. The summand is

$$
\prod_{J\in\mathcal J}
\omega_{g_J,|J|+|N_J|}\bigl((\sigma^j(z))_{j\in J},(z_i)_{i\in N_J}\bigr),
$$

omitting any choice containing a factor of type $(0,1)$.

## Depends on

- [Meromorphic maps to the projective line](../../hurwitz-and-topological-recursion/is-meromorphic-map.md)
- [Symmetric fundamental bidifferentials](../../hurwitz-and-topological-recursion/is-fundamental-bidifferential.md)
- [Ramification in source charts](../../hurwitz-and-topological-recursion/ramification-locus.md)

## Proof depends on

- [Symmetric fundamental bidifferentials](../../hurwitz-and-topological-recursion/is-fundamental-bidifferential.md)

## Expansion

Separate the pullbacks by local deck transformations, the partition sum with its genus and stability conditions, and the residue operation on meromorphic multidifferentials.

## Sources

- [S. Charbonnier, N. K. Chidambaram, E. Garcia-Failde and A. Giacchetto, *Shifted Witten classes and topological recursion* (arXiv:2203.16523v2, §2.3, Definition 2.10, (2.35), with base point $o=\infty$; Theorem 5.4, (5.9))][charbonnier2024shifted].

[charbonnier2024shifted]: https://arxiv.org/abs/2203.16523v2
