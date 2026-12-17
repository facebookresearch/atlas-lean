# Critical local extension decoupling for the three-dimensional light cone

Fix a nonnegative continuous profile $w_0$ on $\mathbb R^3$ whose Fourier transform is supported in the closed unit ball and such that $c_0(1+|x|)^{-30}\le w_0(x)\le (1+|x|)^{-30}$ for some $c_0>0$. The Fourier transform has phase $e^{-2\pi i x\cdot\xi}$. For a ball $B$ of radius $N$ centered at $b$, set $w_B(x)=w_0((x-b)/N)$ and $\|F\|_{L^6(w_B)}=(\int_{\mathbb R^3}|F(x)|^6w_B(x)\,dx)^{1/6}$. This profile is fixed independently of all sector and estimate parameters.

Let $A=\{\xi\in\mathbb R^2:1\le|\xi|\le2\}$. For $N>1$ let $k$ be the least nonnegative integer with $2\pi 2^{-k}\le N^{-1/2}$. Let $\mathcal A_N$ partition $A$, up to boundary rays, into full radial sectors by dividing $[-\pi,\pi)$ into $2^k$ equal angular intervals. For $g\in L^1(A)$ and measurable $U\subseteq A$, define $E_Ug(x)=\int_U g(\xi)e^{2\pi i(x_1\xi_1+x_2\xi_2+x_3|\xi|)}\,d\xi$ for $x\in\mathbb R^3$, with planar Lebesgue measure $d\xi$. For every $\varepsilon>0$ there exists $C>0$, depending only on $\varepsilon,w_0$, such that for every $N>1$, every such $g$, and every radius-$N$ ball $B$,

$$\|E_Ag\|_{L^6(B)}\le C N^\varepsilon\left(\sum_{S'\in\mathcal A_N}\|E_{S'}g\|_{L^6(w_B)}^2\right)^{1/2}.$$

## Depends on

None.

## Proof depends on

- [Iteration of angular decoupling at fixed radial thickness](cone-sector-angular-iteration.md)

## Sources

- J. Bourgain and C. Demeter, The proof of the l² decoupling conjecture, Ann. of Math. 182(1) (2015), 351–389, doi:10.4007/annals.2015.182.1.9; arXiv:1403.5335v3, Section 8, equation (52) and its derivation after Proposition 8.2, arXiv pp. 29–31; Section 2.1, equation (8), for the weight convention.
