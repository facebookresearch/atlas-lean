# One-step angular decoupling on a short three-dimensional cone sector

Fix a nonnegative continuous profile $w_0$ on $\mathbb R^3$ whose Fourier transform is supported in the closed unit ball and such that $c_0(1+|x|)^{-30}\le w_0(x)\le (1+|x|)^{-30}$ for some $c_0>0$. The Fourier transform has phase $e^{-2\pi i x\cdot\xi}$. For a ball $B$ of radius $N$ centered at $b$, set $w_B(x)=w_0((x-b)/N)$ and $\|F\|_{L^6(w_B)}=(\int_{\mathbb R^3}|F(x)|^6w_B(x)\,dx)^{1/6}$. This profile is fixed independently of all sector and estimate parameters.

Fix $\mu,\nu>0$ with $2\mu+\nu\le 1$ and $2\mu\ge\nu$. Let $N>1$, let $I\subset[1,2]$ have length $N^{-\nu}$, and let $J\subset(-\pi/2,\pi/2)$ have length in $[N^{-\mu}/2,N^{-\mu}]$. Define $S=\{(r\cos\alpha,r\sin\alpha):r\in I,\ \alpha\in J\}$. Put $h=N^{-\mu-\nu/2}$. Partition $J$, up to endpoints, into finitely many subintervals with lengths in $[h/2,h]$, and let $\mathcal S$ consist of the corresponding sectors with radial interval $I$. In particular, the partition into $\lceil |J|/h\rceil$ equal intervals is admissible. For $g\in L^1(S)$ and measurable $U\subseteq S$, define

$$E_Ug(x)=\int_U g(\xi)e^{2\pi i(x_1\xi_1+x_2\xi_2+x_3|\xi|)}\,d\xi,\qquad x\in\mathbb R^3,$$

where $d\xi$ is planar Lebesgue measure. For every $\varepsilon>0$ there exists $C>0$, depending only on $\varepsilon,\mu,\nu,w_0$, such that for every admissible partition, every such $g$, and every radius-$N$ ball $B$,

$$\|E_Sg\|_{L^6(w_B)}\le C N^{\nu\varepsilon}\left(\sum_{S'\in\mathcal S}\|E_{S'}g\|_{L^6(w_B)}^2\right)^{1/2}.$$

## Depends on

None.

## Proof depends on

- [Parabolic approximation of a short three-dimensional cone sector](cone-sector-parabola-approximation.md)
- [Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid](bourgain-demeter-paraboloid-decoupling.md)

## Sources

- J. Bourgain and C. Demeter, The proof of the l² decoupling conjecture, Ann. of Math. 182(1) (2015), 351–389, doi:10.4007/annals.2015.182.1.9; arXiv:1403.5335v3, Section 8, Proposition 8.1 and its proof, arXiv pp. 29–30; Section 4, Proposition 4.1, for parabolic rescaling; Section 2.1, equation (8), for the weight convention.
