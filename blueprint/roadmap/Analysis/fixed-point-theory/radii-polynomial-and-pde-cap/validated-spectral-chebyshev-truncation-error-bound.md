# Validated spectral Chebyshev truncation error bound for nonlinear PDEs

For a polynomial-nonlinearity differential operator formulated in integrated Chebyshev coordinates from $\ell^1_\nu$ ($\nu > 1$) into its weighted codomain space, an interval-certified radii-polynomial enclosure around an $N$-mode approximation $\bar{a}$ certifies both the exact solution $a_* \in \ell^1_\nu$ and explicit uniform and geometric tail bounds.

**Theorem (Lessard–Reinhardt).** Let $\nu > 1$, let $N \ge 2$, and define the weighted codomain Banach space $Y := \{b = (b_k)_{k \ge 0} : \|b\|_Y := |b_0| + 2 \sum_{k=1}^\infty k^{-1} |b_k| \nu^k < \infty\}$. Consider an integrated Chebyshev zero-finding map $F : \ell^1_\nu \to Y$ with linear boundary/initial row $F_0(a) = \ell_0(a)$ (with $\ell_0 \in (\ell^1_\nu)^*$, part of $\Pi_N F$) and integrated modes

$$
F_k(a) := 2 k a_k + (\mathcal{P}(a))_{k-1} - (\mathcal{P}(a))_{k+1} \qquad (k \ge 1),
$$

where $\mathcal{P}(a)$ is a finite polynomial in $a$ of total degree $d_P \ge 1$ under discrete Chebyshev convolution $*$, so that $F = L + \mathcal{N}$ has strictly diagonal tail $(L_\infty a)_k = 2k a_k$ ($k \ge N$). Let $\bar{a} = (\bar{a}_0, \dots, \bar{a}_{N-1}, 0, \dots) \in \ell^1_\nu$ be a finite $N$-mode approximation, and let $A = A_N \Pi_N + L_\infty^{-1} \Pi_\infty \in \mathcal{B}(Y, \ell^1_\nu)$ with $(L_\infty^{-1} b)_k = (2k)^{-1} b_k$ for $k \ge N$.

1. **Finite-support residual:** The image $F(\bar{a})$ vanishes identically for all mode indices $k > d_P (N - 1) + 1$, so $\|A F(\bar{a})\|_{\ell^1_\nu}$ is a finite sum rigorously bounded by an interval-arithmetic constant $Y_0$.
2. **Explicit $Z_1$ tail bound:** Because $\sup_{k \ge N} \frac{1}{2k} (\nu + \nu^{-1}) = \frac{\nu + \nu^{-1}}{2N}$ bounds the tridiagonal shift composed with $L_\infty^{-1}$ in $\mathcal{B}(\ell^1_\nu)$, the coupling-and-tail operator $B_1 = -A_N \Pi_N DF(\bar{a}) \Pi_\infty - L_\infty^{-1} \Pi_\infty D\mathcal{N}(\bar{a})$ satisfies an explicit finite-computation upper bound $Z_1 \ge \|B_1\|_{\mathcal{B}(\ell^1_\nu)}$.
3. **Certified truncation and uniform error bounds:** If interval-arithmetic evaluation $\mathbf{P}(r_0)$ of $p(r) = Y_0 + (Z_0 + Z_1 - 1)r + Z_2 r^2$ at $r_0 > 0$ has strictly negative upper endpoint $\overline{p}(r_0) := \sup \mathbf{P}(r_0) < 0$, then the exact solution $a_* \in \ell^1_\nu$ exists uniquely in $\overline{B_{r_0}(\bar{a})}$, and the corresponding exact function $u_*$ and $N$-mode polynomial approximation $\bar{u}_N$ obey

$$
\|u_* - \bar{u}_N\|_{C^0([-1, 1])} \le \|a_* - \bar{a}\|_{\ell^1_\nu} \le r_0, \qquad |a_{*,k}| \le \frac{r_0}{2} \nu^{-k} \quad (k \ge N).
$$

## Remarks

Because the tail operator norm $\|L_\infty^{-1} \Pi_\infty D\mathcal{N}(\bar{a})\|_{\mathcal{B}(\ell^1_\nu)}$ shrinks proportionally to $\frac{\nu + \nu^{-1}}{2N}$, increasing the truncation order $N$ typically reduces $Z_1$ until $Z_0 + Z_1 < 1$ holds (Lessard and Reinhardt 2014, Section 3).

## Depends on

- [Weighted Chebyshev Banach algebra l^1_nu](weighted-chebyshev-banach-algebra-l1-nu.md)
- [Finite-truncation projection and tail operator bounds for PDE operators](finite-truncation-projection-and-tail-operator-bounds.md)
- [Interval-arithmetic certification of the radii polynomial condition](interval-arithmetic-radii-polynomial-certification.md)

## Proof depends on

- [Weighted Chebyshev Banach algebra l^1_nu](weighted-chebyshev-banach-algebra-l1-nu.md)
- [Finite-truncation projection and tail operator bounds for PDE operators](finite-truncation-projection-and-tail-operator-bounds.md)
- [Interval-arithmetic certification of the radii polynomial condition](interval-arithmetic-radii-polynomial-certification.md)

## Sources

- J.-P. Lessard and C. Reinhardt, *Rigorous numerics for nonlinear differential equations using Chebyshev series*, SIAM J. Numer. Anal. 52(1) (2014), 1–22, Sections 2–3, [DOI:10.1137/13090883x](https://doi.org/10.1137/13090883x).
- J. B. van den Berg and J.-P. Lessard, *Rigorous numerics in dynamics*, Notices Amer. Math. Soc. 62(9) (2015), 1057–1061, [DOI:10.1090/noti1276](https://doi.org/10.1090/noti1276).
