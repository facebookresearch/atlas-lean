# Cancès–Le Bris convergence theorem for Roothaan and optimal-damping SCF iterations

For discretized Hartree–Fock, the Roothaan iteration decreases a two-state energy, so the even and the odd iterates settle down separately: the limit points are either aufbau solutions or pairs of distinct states between which the iteration oscillates. The optimal damping algorithm decreases the energy and its limit points are aufbau solutions.

Work in an orthonormal real basis of $N_b$ spin orbitals and fix $1\le N<N_b$. Let $\mathcal S$ be the real symmetric $N_b\times N_b$ matrices with $\braket{A,B}=\operatorname{tr}(AB)$, $\mathcal P_N=\{D\in\mathcal S:D^2=D,\ \operatorname{tr}D=N\}$ and $\mathcal C_N=\{D\in\mathcal S:0\le D\le I,\ \operatorname{tr}D=N\}$, the convex hull of $\mathcal P_N$. Let $h\in\mathcal S$ and let $G:\mathcal S\to\mathcal S$ be linear with $\operatorname{tr}(G(D)D')=\operatorname{tr}(G(D')D)$; for Hartree–Fock, $G(D)_{ij}=\sum_{kl}\big((ij|kl)-(il|kj)\big)D_{kl}$ with real two-electron integrals having the usual permutation symmetries. Set $F(D)=h+G(D)$ and $E(D)=\operatorname{tr}(hD)+\frac12\operatorname{tr}(G(D)D)$. If the eigenvalues $\varepsilon_1\le\cdots\le\varepsilon_{N_b}$ of $F\in\mathcal S$ satisfy $\varepsilon_N<\varepsilon_{N+1}$, let $\Phi(F)\in\mathcal P_N$ be the orthogonal projector onto the eigenvectors of $\varepsilon_1,\dots,\varepsilon_N$ (aufbau). An aufbau solution is a $D\in\mathcal P_N$ with $D=\Phi(F(D))$.

1. (Roothaan.) Let $D_0\in\mathcal P_N$ and $D_{k+1}=\Phi(F(D_k))$, and assume uniform well-posedness: $\varepsilon_{N+1}(F(D_k))-\varepsilon_N(F(D_k))\ge\gamma>0$ for all $k$. Let

$$\mathcal E(D,D')=\operatorname{tr}(hD)+\operatorname{tr}(hD')+\operatorname{tr}(G(D)D'),$$

so that $\mathcal E(D,D)=2E(D)$. Then $\mathcal E(D_k,D_{k+1})$ is nonincreasing in $k$ and converges to a critical value $\lambda$ of $\mathcal E$ on $\mathcal P_N\times\mathcal P_N$, $\sum_k\|D_{k+2}-D_k\|^2<\infty$ (Hilbert–Schmidt norm), so $\|D_{k+2}-D_k\|\to0$, and every limit point $(\bar D,\bar D')$ of $(D_{2k},D_{2k+1})$ is a critical point of $\mathcal E$ on $\mathcal P_N\times\mathcal P_N$ with value $\lambda$, satisfying $\bar D'=\Phi(F(\bar D))$ and $\bar D=\Phi(F(\bar D'))$. If $\bar D=\bar D'$, then $\bar D$ is an aufbau solution; if some limit point has $\bar D\ne\bar D'$, the sequence $(D_k)$ does not converge.

2. (Optimal damping.) Let $\tilde D_0\in\mathcal C_N$; given $\tilde D_k$, set $D_{k+1}=\Phi(F(\tilde D_k))$, choose $t_k\in[0,1]$ minimizing $t\mapsto E\big((1-t)\tilde D_k+tD_{k+1}\big)$ and set $\tilde D_{k+1}=(1-t_k)\tilde D_k+t_kD_{k+1}$. Assume $\varepsilon_{N+1}(F(\tilde D_k))-\varepsilon_N(F(\tilde D_k))\ge\gamma>0$ for all $k$. Then $E(\tilde D_{k+1})\le E(\tilde D_k)$, and every limit point $\tilde D$ of $(\tilde D_k)$ lies in $\mathcal P_N$ and is an aufbau solution.

## Context

Graduate numerical analysis of quantum chemistry. Part 1 explains the frequently observed two-state oscillation of the undamped Roothaan iteration; part 2 underlies energy-decreasing damping strategies that avoid it. Neither part asserts convergence of the whole sequence, and the gap assumption cannot be dropped: at a degenerate highest occupied level the aufbau map is undefined.

## Depends on

- [Roothaan–Hall equations](roothaan-hall-equations.md)
- [Energy of a Slater determinant](hartree-fock-energy-of-a-determinant.md)

## Proof depends on

- [Roothaan–Hall equations](roothaan-hall-equations.md)

## Expansion

By the symmetry of $G$, $\mathcal E(D_k,D_{k+1})-\mathcal E(D_{k+1},D_{k+2})=\operatorname{tr}\big(F(D_{k+1})(D_k-D_{k+2})\big)$. For $F$ with gap $\gamma$ and $P=\Phi(F)$, every $D\in\mathcal C_N$ satisfies $\operatorname{tr}(FD)-\operatorname{tr}(FP)\ge\frac{\gamma}{2}\|D-P\|^2$ (diagonalize $F$ and compare the occupied and virtual blocks). Since $\mathcal E$ is bounded below on the compact set $\mathcal P_N\times\mathcal P_N$, part 1 follows; the limit relations use the continuity of $\Phi$ on matrices with gap at least $\gamma$, which persists in the limit. For part 2, $E$ is quadratic along the segment with slope $s_k=\operatorname{tr}\big(F(\tilde D_k)(D_{k+1}-\tilde D_k)\big)\le-\frac{\gamma}{2}\|D_{k+1}-\tilde D_k\|^2$ at $t=0$ and bounded curvature, so the optimal step decreases $E$ by at least $c\min(|s_k|,s_k^2)$; hence $s_k\to0$. At a limit point $\tilde D$, $\tilde D$ minimizes $\operatorname{tr}(F(\tilde D)\,\cdot)$ on $\mathcal C_N$, and with a gap the unique minimizer is $\Phi(F(\tilde D))$. A good expansion adds pages for the matrix Hartree–Fock model with the aufbau map $\Phi$, the continuity of $\Phi$ on matrices with a spectral gap, and the trace inequality above.

## Sources

- Eric Cancès and Claude Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (4) (2000) 749–774, <https://doi.org/10.1051/m2an:2000102>: Section 3, Theorem 7 (the Roothaan algorithm, stated for the Hartree–Fock equations in infinite dimension under uniform well-posedness), the discussion after it, and Remark 8 (in finite dimension uniform well-posedness reduces to a uniform gap between the $N$th and $(N+1)$th eigenvalues of the Fock matrix). Part 1 is the finite-dimensional case.
- Eric Cancès and Claude Le Bris, *Can we outperform the DIIS approach for electronic structure calculations?*, International Journal of Quantum Chemistry 79 (2) (2000) 82–90, <https://doi.org/10.1002/1097-461X(2000)79:2%3C82::AID-QUA3%3E3.0.CO;2-I>: introduces the relaxed constrained algorithms on $\mathcal C_N$, of which the optimal damping algorithm of part 2 is one, built so that the energy decreases at each step; cited as a whole, without a section locator.
- Eric Cancès, *SCF algorithms for HF electronic calculations*, in M. Defranceschi and C. Le Bris (eds.), *Mathematical Models and Methods for Ab Initio Quantum Chemistry*, Lecture Notes in Chemistry 74, Springer, 2000, pp. 17–43, <https://doi.org/10.1007/978-3-642-57237-1_2>: the convergence of the optimal damping iterates towards aufbau solutions (part 2); cited as a whole, without a section locator.
- Antoine Levitt, *Convergence of gradient-based algorithms for the Hartree-Fock equations*, ESAIM: Mathematical Modelling and Numerical Analysis 46 (6) (2012) 1321–1336, <https://doi.org/10.1051/m2an/2012008>, also <https://arxiv.org/abs/1109.5473>: Section 1, second paragraph, summarizes part 2 as proved by Cancès and Le Bris: the optimal damping algorithm decreases the energy, consecutive iterates satisfy $\|D_k-D_{k-1}\|\to0$, and, citing the Lecture Notes chapter above, the iterates converge numerically towards an aufbau solution.
