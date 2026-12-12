# Cancès–Le Bris convergence theorem for Roothaan and optimal-damping SCF iterations

For discretized Hartree–Fock, the Roothaan iteration decreases a two-state energy, so consecutive even and odd iterates become stationary: it converges or ends in a two-state oscillation. The optimal damping algorithm decreases the energy and its limit points are aufbau solutions.

Work in an orthonormal real basis of $N_b$ spin orbitals and fix $1\le N<N_b$. Let $\mathcal S$ be the real symmetric $N_b\times N_b$ matrices with $\braket{A,B}=\operatorname{tr}(AB)$, $\mathcal P_N=\{D\in\mathcal S:D^2=D,\ \operatorname{tr}D=N\}$ and $\mathcal C_N=\{D\in\mathcal S:0\le D\le I,\ \operatorname{tr}D=N\}$, the convex hull of $\mathcal P_N$. Let $h\in\mathcal S$ and let $G:\mathcal S\to\mathcal S$ be linear with $\operatorname{tr}(G(D)D')=\operatorname{tr}(G(D')D)$; for Hartree–Fock, $G(D)_{ij}=\sum_{kl}\big((ij|kl)-(il|kj)\big)D_{kl}$ with real two-electron integrals having the usual permutation symmetries. Set $F(D)=h+G(D)$ and $E(D)=\operatorname{tr}(hD)+\frac12\operatorname{tr}(G(D)D)$. If the eigenvalues $\varepsilon_1\le\cdots\le\varepsilon_{N_b}$ of $F\in\mathcal S$ satisfy $\varepsilon_N<\varepsilon_{N+1}$, let $\Phi(F)\in\mathcal P_N$ be the orthogonal projector onto the eigenvectors of $\varepsilon_1,\dots,\varepsilon_N$ (aufbau). An aufbau solution is a $D\in\mathcal P_N$ with $D=\Phi(F(D))$.

1. (Roothaan.) Let $D_0\in\mathcal P_N$ and $D_{k+1}=\Phi(F(D_k))$, and assume uniform well-posedness: $\varepsilon_{N+1}(F(D_k))-\varepsilon_N(F(D_k))\ge\gamma>0$ for all $k$. With $\mathcal E(D,D')=\operatorname{tr}(hD)+\operatorname{tr}(hD')+\operatorname{tr}(G(D)D')$,

$$\mathcal E(D_{k+1},D_{k+2})\le\mathcal E(D_k,D_{k+1})-\gamma\,\|D_{k+2}-D_k\|^2/2,$$

so $\sum_k\|D_{k+2}-D_k\|^2<\infty$ and $\|D_{k+2}-D_k\|\to0$. Every limit point $(\bar D,\bar D')$ of $(D_{2k},D_{2k+1})$ satisfies $\bar D'=\Phi(F(\bar D))$ and $\bar D=\Phi(F(\bar D'))$; if $\bar D=\bar D'$ it is an aufbau solution, otherwise the iteration oscillates between two states.

2. (Optimal damping.) Let $\tilde D_0\in\mathcal C_N$; given $\tilde D_k$, set $D_{k+1}=\Phi(F(\tilde D_k))$, choose $t_k\in[0,1]$ minimizing $t\mapsto E\big((1-t)\tilde D_k+tD_{k+1}\big)$ and set $\tilde D_{k+1}=(1-t_k)\tilde D_k+t_kD_{k+1}$. Assume $\varepsilon_{N+1}(F(\tilde D_k))-\varepsilon_N(F(\tilde D_k))\ge\gamma>0$ for all $k$. Then $E(\tilde D_{k+1})\le E(\tilde D_k)$, and every limit point $\tilde D$ of $(\tilde D_k)$ lies in $\mathcal P_N$ and is an aufbau solution.

## Context

Graduate numerical analysis of quantum chemistry. Part 1 explains the frequently observed two-state oscillation of the undamped Roothaan iteration; part 2 underlies energy-decreasing damping strategies that avoid it. Neither part asserts convergence of the whole sequence, and the gap assumption cannot be dropped: at a degenerate highest occupied level the aufbau map is undefined.

## Depends on

- [Roothaan–Hall equations](../hartree-fock-theory/roothaan-hall-equations.md)
- [Energy of a Slater determinant](../hartree-fock-theory/hartree-fock-energy-of-a-determinant.md)

## Proof depends on

- [Roothaan–Hall equations](../hartree-fock-theory/roothaan-hall-equations.md)

## Expansion

By the symmetry of $G$, $\mathcal E(D_k,D_{k+1})-\mathcal E(D_{k+1},D_{k+2})=\operatorname{tr}\big(F(D_{k+1})(D_k-D_{k+2})\big)$. For $F$ with gap $\gamma$ and $P=\Phi(F)$, every $D\in\mathcal C_N$ satisfies $\operatorname{tr}(FD)-\operatorname{tr}(FP)\ge\frac{\gamma}{2}\|D-P\|^2$ (diagonalize $F$ and compare the occupied and virtual blocks). Since $\mathcal E$ is bounded below on the compact set $\mathcal P_N\times\mathcal P_N$, part 1 follows; the limit relations use the continuity of $\Phi$ on matrices with gap at least $\gamma$, which persists in the limit. For part 2, $E$ is quadratic along the segment with slope $s_k=\operatorname{tr}\big(F(\tilde D_k)(D_{k+1}-\tilde D_k)\big)\le-\frac{\gamma}{2}\|D_{k+1}-\tilde D_k\|^2$ at $t=0$ and bounded curvature, so the optimal step decreases $E$ by at least $c\min(|s_k|,s_k^2)$; hence $s_k\to0$. At a limit point $\tilde D$, $\tilde D$ minimizes $\operatorname{tr}(F(\tilde D)\,\cdot)$ on $\mathcal C_N$, and with a gap the unique minimizer is $\Phi(F(\tilde D))$. Needed: the matrix Hartree–Fock model, the aufbau map and its continuity under a spectral gap, and the trace inequality above.

## Sources

- Eric Cancès and Claude Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000) 749–774, <https://doi.org/10.1051/m2an:2000102>.
