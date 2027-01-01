# The $r$-Airy constraints and the string solution

Fix an integer $r\ge 2$. Consider the $\mathcal W(\mathfrak{gl}_r)$ system of the $(r,r+1)$ quantum Airy structure. In the mode convention of Borot–Bouchard–Chidambaram–Creutzig–Noshchenko, $W_k^i$ is the coefficient of $z^{-k-1}$ in the $i$-th twist field, with zero charge $J_0=0$. Let $H_k^i$ be the operator obtained from $W_k^i$ by the dilaton shift $J_{-(r+1)}\mapsto J_{-(r+1)}-1$ of the Heisenberg modes. The $W_r$-constraints are

$$
H_k^i Z=0\qquad (1\le i\le r,\quad k\ge \delta_{i,1}).
$$

Here the operators act in the Airy coordinates of (4.6) and (4.9) of that work, not directly in the descendant variables.

**Theorem.** These constraints have a unique formal partition function with constant term $1$. It is the partition function of Bouchard–Eynard recursion on the $r$-Airy curve. In the descendant convention of Charbonnier–Chidambaram–Garcia-Failde–Giacchetto, the constraints are equivalent to the $r$-KdV $\tau$-function condition together with the string equation: for $F=\log Z$,

$$
\left(\partial_{t_0^0}-\sum_{a=0}^{r-2}\sum_{d\ge 0} t_{d+1}^a\partial_{t_d^a}\right)F
=\frac{1}{2\hbar^2}\sum_{a=0}^{r-2}t_0^a t_0^{r-2-a}.
$$

More precisely, for $g\ge 0$, $n\ge 1$, $2g-2+n>0$, expand $(-r)^{1-g}\omega_{g,n}$ from $x=z^r$, $y=z$ in products of the forms

$$
d\xi^{k,a}_0(z)=d\left[\left(\frac{1}{rz^{r-1}}\frac{d}{dz}\right)^k(-z^{-a-1})\right],\qquad k\ge 0,\quad 0\le a\le r-2.
$$

In the descendant convention each ordered coefficient contributes to $F$ with multiplier $\hbar^{2g-2}\prod_{j=1}^n t_{k_j}^{a_j}/n!$.

## Depends on

- [Bouchard–Eynard recursion on the $r$-Airy curve](airy-recursion.md)
- [Gel'fand–Dikii $\tau$-functions in descendant variables](tau-functions.md)

## Proof depends on

- [Bouchard–Eynard recursion on the $r$-Airy curve](airy-recursion.md)
- [Gel'fand–Dikii $\tau$-functions in descendant variables](tau-functions.md)

## Expansion

Separate the twisted Heisenberg representation and its shifted modes, the higher loop equations for the $r$-Airy curve, and the characterization and uniqueness of the string solution by the constraints.

## Sources

- [G. Borot, V. Bouchard, N. K. Chidambaram, T. Creutzig and D. Noshchenko, *Higher Airy structures, W algebras and topological recursion* (arXiv:1812.08738v4, Definitions 4.4, 4.6 and 4.8, Corollary 4.7, Theorem 4.9 with $s=r+1$, and §6.1(ii), (iv)–(v), pp. 73–74)][borot2024higher].
- [S. Charbonnier, N. K. Chidambaram, E. Garcia-Failde and A. Giacchetto, *Shifted Witten classes and topological recursion* (arXiv:2203.16523v2, (5.9)–(5.13), Theorem 5.6 and its proof, items 1–4, pp. 27–28)][charbonnier2024shifted].
- [T. J. Jarvis, T. Kimura and A. Vaintrob, *Moduli spaces of higher spin curves and integrable hierarchies* (arXiv:math/9905034v4, Theorem 5.4, (55)–(56), and Definition 7.2, (66), for the ungraded string equation)][jarvis2001higher].

[borot2024higher]: https://arxiv.org/abs/1812.08738v4
[charbonnier2024shifted]: https://arxiv.org/abs/2203.16523v2
[jarvis2001higher]: https://arxiv.org/abs/math/9905034v4
