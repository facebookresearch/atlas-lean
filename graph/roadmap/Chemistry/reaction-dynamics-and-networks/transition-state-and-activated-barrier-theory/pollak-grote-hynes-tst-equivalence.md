# Pollak Equivalence of Grote–Hynes and Multidimensional TST

For a parabolic barrier coupled bilinearly to harmonic bath oscillators, the unstable normal mode of the full system–bath Hessian at the saddle has growth rate equal to the Grote–Hynes reactive frequency, and multidimensional transition-state theory across that mode reproduces the Grote–Hynes rate exactly.

Let $n\ge 1$ and consider the system–bath Hamiltonian in mass-weighted coordinates

$$
H=\frac{p^2}{2}+U(q)+\sum_{j=1}^{n}\Bigl[\frac{p_j^2}{2}+\frac{\omega_j^2}{2}\Bigl(x_j-\frac{c_j}{\omega_j^2}\,q\Bigr)^2\Bigr],
$$

with bath frequencies $\omega_j>0$ and couplings $c_j\in\mathbb{R}$, whose reduced dynamics for $q$ is the generalized Langevin equation with friction kernel $\zeta(t)=\sum_j(c_j^2/\omega_j^2)\cos(\omega_jt)$ and Laplace transform $\hat\zeta(\lambda)=\sum_j\frac{c_j^2}{\omega_j^2}\frac{\lambda}{\lambda^2+\omega_j^2}$. Assume $U\in C^2$ has a nondegenerate well at $q_a$ with $U(q_a)=0$ and $U''(q_a)=\omega_a^2>0$ and a barrier at $q_b$ with $U(q_b)=E_b>0$ and $U''(q_b)=-\omega_b^2 < 0$; then $(q_b,x_j=c_jq_b/\omega_j^2,0)$ is a saddle of $H$ and $(q_a,x_j=c_jq_a/\omega_j^2,0)$ a minimum, both with energy equal to $U$ there.

Theorem.

1. The Hessian $K_b$ of the potential part of $H$ at the saddle has exactly one negative eigenvalue $-\lambda^{\ddagger2}$ with $\lambda^{\ddagger}>0$, and $\lambda^{\ddagger}$ is the unique positive root of $\lambda^2+\lambda\hat\zeta(\lambda)=\omega_b^2$, that is, $\lambda^{\ddagger}=\lambda_r$, the Grote–Hynes reactive frequency.
2. With $\mu_1,\dots,\mu_n>0$ the stable normal-mode frequencies at the saddle, $\det K_b=-\omega_b^2\prod_j\omega_j^2=-\lambda_r^2\prod_i\mu_i^2$, and the Hessian at the minimum has determinant $\omega_a^2\prod_j\omega_j^2$. Hence the harmonic multidimensional transition-state rate across the dividing surface $\rho=0$ normal to the unstable mode $\rho$ is

$$
k_{\mathrm{TST}}^{(n+1)}=\frac{1}{2\pi}\,\frac{\omega_a\prod_j\omega_j}{\prod_i\mu_i}\,e^{-E_b/(k_BT)}=\frac{\lambda_r}{\omega_b}\,\frac{\omega_a}{2\pi}\,e^{-E_b/(k_BT)},
$$

which is the Grote–Hynes rate $\kappa_{\mathrm{GH}}\,k_{\mathrm{TST}}^{(1)}$ with $\kappa_{\mathrm{GH}}=\lambda_r/\omega_b$.
3. If $U$ is exactly quadratic near $q_b$ on the region explored by barrier-crossing trajectories, the unstable mode decouples from the stable modes, so no trajectory recrosses $\rho=0$ and the transition-state rate across it equals the exact reactive flux of the parabolic barrier.

Here the bath is finite; for a continuum bath the statements hold in the limit in which $\zeta$ converges to a continuous integrable kernel.

## Context

Pollak's observation reinterprets solvent friction as a rotation of the reaction coordinate in a larger space: Grote–Hynes and Kramers rates are ordinary transition-state rates once the bath is included. This underlies variational transition-state treatments of dissipative and condensed-phase reactions.

## Depends on

- [Grote–Hynes Non-Markovian Barrier Transmission Theorem](grote-hynes-frequency-dependent-friction-rate.md)

## Proof depends on

- [Eyring–Evans–Polanyi Absolute Transition-State Rate Formula](eyring-evans-polanyi-tst-rate.md)
- [Grote–Hynes Non-Markovian Barrier Transmission Theorem](grote-hynes-frequency-dependent-friction-rate.md)

## Expansion

The Hessian at the saddle has entries $-\omega_b^2+\sum_jc_j^2/\omega_j^2$ in the $qq$ position, $-c_j$ in the $qx_j$ positions and $\omega_j^2$ on the bath diagonal; the Schur complement shows that $-\lambda^2$ is an eigenvalue iff $\lambda^2-\omega_b^2+\sum_jc_j^2\lambda^2/(\omega_j^2(\omega_j^2+\lambda^2))=0$, which is $\lambda^2+\lambda\hat\zeta(\lambda)=\omega_b^2$; the left side minus $\omega_b^2$ is strictly increasing in $\lambda>0$, giving uniqueness, and Sylvester's law of inertia with the Schur complement gives exactly one negative eigenvalue. The same Schur complement gives both determinants, and harmonic transition-state theory (the Eyring formula with classical harmonic partition functions) turns the frequency ratio into the stated rate. For item 3, the quadratic Hamiltonian separates in normal modes, so motion along $\rho$ is an inverted oscillator independent of the rest and crosses $\rho=0$ at most once. Prerequisites are Schur-complement determinant and inertia formulas, simultaneous diagonalization of quadratic kinetic and potential forms, classical harmonic partition functions, and the separation of a quadratic Hamiltonian into normal modes.

## Sources

- E. Pollak, Theory of activated rate processes: A new derivation of Kramers' expression, J. Chem. Phys. 85 (1986) 865–867. [doi:10.1063/1.451294](https://doi.org/10.1063/1.451294)
