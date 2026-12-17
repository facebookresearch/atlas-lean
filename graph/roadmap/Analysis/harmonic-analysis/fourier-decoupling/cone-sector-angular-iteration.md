# Iteration of angular decoupling at fixed radial thickness

Fix a nonnegative continuous profile $w_0$ on $\mathbb R^3$ whose Fourier transform is supported in the closed unit ball and such that $c_0(1+|x|)^{-30}\le w_0(x)\le (1+|x|)^{-30}$ for some $c_0>0$. The Fourier transform has phase $e^{-2\pi i x\cdot\xi}$. For a ball $B$ of radius $N$ centered at $b$, set $w_B(x)=w_0((x-b)/N)$ and $\|F\|_{L^6(w_B)}=(\int_{\mathbb R^3}|F(x)|^6w_B(x)\,dx)^{1/6}$. This profile is fixed independently of all sector and estimate parameters.

Let $M\ge2$ be an integer, put $\nu=1/M$, and let $N>1$. Take intervals $I\subset[1,2]$ of length $N^{-\nu}$ and $J\subset(-\pi/2,\pi/2)$ of length in $[N^{-\nu/2}/2,N^{-\nu/2}]$. Set $S=\{(r\cos\alpha,r\sin\alpha):r\in I,\ \alpha\in J\}$. Let $k$ be the least nonnegative integer for which $2^{-k}|J|\le N^{-1/2}$. Partition $J$ into $2^k$ equal intervals, up to endpoints, and let $\mathcal D$ be the sectors with those angular intervals and radial interval $I$. The angular lengths lie in $[N^{-1/2}/2,N^{-1/2}]$. For $g\in L^1(S)$ and measurable $U\subseteq S$, define $E_Ug(x)=\int_U g(\xi)e^{2\pi i(x_1\xi_1+x_2\xi_2+x_3|\xi|)}\,d\xi$ for $x\in\mathbb R^3$, with planar Lebesgue measure $d\xi$. For every $\varepsilon>0$ there exists $C>0$, depending only on $\varepsilon,M,w_0$, such that for every such $N,I,J,g$ and every radius-$N$ ball $B$,

$$\|E_Sg\|_{L^6(B)}\le C N^\varepsilon\left(\sum_{\Delta\in\mathcal D}\|E_\Delta g\|_{L^6(w_B)}^2\right)^{1/2}.$$

## Depends on

None.

## Proof depends on

- [One-step angular decoupling on a short three-dimensional cone sector](cone-sector-one-step-decoupling.md)

## Sources

- J. Bourgain and C. Demeter, The proof of the l² decoupling conjecture, Ann. of Math. 182(1) (2015), 351–389, doi:10.4007/annals.2015.182.1.9; arXiv:1403.5335v3, Section 8, Proposition 8.2 and its proof, arXiv p. 30; Section 2.1, equation (8), for the weight convention.
