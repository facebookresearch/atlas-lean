# Hairer-Lubich Long-Time Energy Conservation for Oscillatory Systems

For Hamiltonian systems with one high frequency $\omega$, filtered trigonometric integrators with non-resonant step sizes conserve the total energy and the oscillatory energy up to $O(h)$ over times $h^{-N+1}$, with constants independent of $\omega$.

Let $q=(q_0,q_1)\in\mathbb{R}^{d_0}\times\mathbb{R}^{d_1}$, $p=\dot q$, $\omega>0$, $\Omega=\operatorname{diag}(0_{d_0},\omega I_{d_1})$, $U:\mathbb{R}^d\to\mathbb{R}$ smooth and $g=-\nabla U$. Consider $\ddot q=-\Omega^2q+g(q)$ with total energy $H(q,p)=\tfrac12\|p\|^2+\tfrac12\|\Omega q\|^2+U(q)$ and oscillatory energy $I(q,p)=\tfrac12\|p_1\|^2+\tfrac12\omega^2\|q_1\|^2$. With $\mathrm{sinc}(\xi)=\sin\xi/\xi$, let $\phi$ be even and real-analytic with $\phi(0)=1$ and $|\phi(\xi)|\le C_\phi|\mathrm{sinc}(\xi/2)|$ for real $\xi$, and let $\psi=\mathrm{sinc}\cdot\phi$. The method is

$$
q_{n+1}-2\cos(h\Omega)q_n+q_{n-1}=h^2\psi(h\Omega)\,g\bigl(\phi(h\Omega)q_n\bigr),\qquad 2h\,\mathrm{sinc}(h\Omega)\,p_n=q_{n+1}-q_{n-1},
$$

started with $q_1$ from the corresponding one-step formula. Let $N\ge2$ be an integer and suppose: (a) $\tfrac12\|p_0\|^2+\tfrac12\|\Omega q_0\|^2\le E$; (b) the values $\phi(h\Omega)q_n$ stay in a fixed compact set $\mathcal K$; (c) $h\omega\ge c_0>0$; (d) the non-resonance condition $|\sin(\tfrac12kh\omega)|\ge c\sqrt h$ holds for $k=1,\dots,N$.

Theorem. There are $h_0>0$ and $C$, depending on $E$, $N$, $c$, $c_0$, $C_\phi$ and bounds on derivatives of $U$ near $\mathcal K$, but not on $n$, $h$ or $\omega$, such that for $0<h\le h_0$

$$
|H(q_n,p_n)-H(q_0,p_0)|\le Ch,\qquad |I(q_n,p_n)-I(q_0,p_0)|\le Ch\qquad\text{for }0\le nh\le h^{-N+1}.
$$

## Context

Stiff bond vibrations in molecular dynamics and in Fermi-Pasta-Ulam chains create a high-frequency, nearly adiabatic oscillatory energy. The theorem shows that suitable large-step integrators conserve both the energy and this adiabatic invariant for very long times, avoiding the slow energy exchange errors of naive schemes.

## Depends on

- [Mollified Impulse Method Error Bounds for Oscillatory Systems](mollified-impulse-error-bound.md)

## Proof depends on

None.

## Expansion

One constructs a modulated Fourier expansion $q_n\approx\sum_{|k|<N}e^{ikn h\omega}z^k(nh)$ of the numerical solution with smooth coefficient functions, whose defect is $O(h^N)$ on an interval of length $O(1)$; condition (d) makes the coefficient equations solvable. The coefficient system has a Lagrangian structure, and invariance under the phase shift $z^k\mapsto e^{ik\theta}z^k$ and under time translation yields two almost-invariants that are $O(h)$-close to $I$ and $H$. Each almost-invariant changes by $O(h^{N})$ per unit time interval, and patching expansions over $h^{-N+1}$ intervals gives the bound. Needed sub-lemmas are existence and bounds of the modulated Fourier coefficients under the filter and non-resonance conditions, the two formal invariants of the modulation system, and the comparison of these invariants with $H$ and $I$.

## Sources

- E. Hairer, C. Lubich, Long-time energy conservation of numerical methods for oscillatory differential equations, SIAM J. Numer. Anal. 38 (2000) 414-441. [doi:10.1137/S0036142999353594](https://doi.org/10.1137/S0036142999353594)
- E. Hairer, C. Lubich, G. Wanner, Geometric Numerical Integration, 2nd ed., Springer Series in Computational Mathematics 31 (2006), Chapter XIII. [doi:10.1007/3-540-30666-8](https://doi.org/10.1007/3-540-30666-8)
