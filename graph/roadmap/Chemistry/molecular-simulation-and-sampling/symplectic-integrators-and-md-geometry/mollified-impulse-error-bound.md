# Mollified Impulse Method Error Bounds for Oscillatory Systems

The mollified impulse method, which evaluates slow forces at filtered positions, is symmetric and symplectic, and for filters bounded by $|\mathrm{sinc}(\xi/2)|$ its position error is $O(h^2)$ with a constant independent of the stiff frequency.

Let $q=(q_0,q_1)\in\mathbb{R}^{d_0}\times\mathbb{R}^{d_1}$, $\omega>0$, and $\Omega=\operatorname{diag}(0_{d_0},\omega I_{d_1})$. Let $W:\mathbb{R}^{d}\to\mathbb{R}$ be smooth, $g=-\nabla W$, and consider $\ddot q=-\Omega^2q+g(q)$ with $p=\dot q$ and total energy $H=\tfrac12\|p\|^2+\tfrac12\|\Omega q\|^2+W(q)$. Let $\mathrm{sinc}(\xi)=\sin\xi/\xi$, let $\phi$ be an even real-analytic function with $\phi(0)=1$ and $|\phi(\xi)|\le C_\phi|\mathrm{sinc}(\xi/2)|$ for all real $\xi$, and put $\psi=\mathrm{sinc}\cdot\phi$ (for example $\phi=\mathrm{sinc}$, $\psi=\mathrm{sinc}^2$). With $\Phi=\phi(h\Omega)$ and $F(q)=\Phi\,g(\Phi q)$, one step of the mollified impulse method is

$$
\begin{aligned}
p_n^{+}&=p_n+\tfrac h2F(q_n), & q_{n+1}&=\cos(h\Omega)q_n+h\,\mathrm{sinc}(h\Omega)p_n^{+},\\
p_{n+1}^{-}&=-\Omega\sin(h\Omega)q_n+\cos(h\Omega)p_n^{+}, & p_{n+1}&=p_{n+1}^{-}+\tfrac h2F(q_{n+1}),
\end{aligned}
$$

equivalently $q_{n+1}-2\cos(h\Omega)q_n+q_{n-1}=h^2\psi(h\Omega)g(\Phi q_n)$.

Theorem. (i) For every $h$ the step map is symplectic and symmetric, being the impulse method for the filtered potential $q\mapsto W(\Phi q)$. (ii) Fix $T>0$, $E>0$, $c_0>0$. Suppose the exact solution with $q(0)=q_0$, $p(0)=p_0$ satisfies $\tfrac12\|p(t)\|^2+\tfrac12\|\Omega q(t)\|^2\le E$ for $0\le t\le T$, and that $g$ and its first two derivatives are bounded on a neighbourhood of the set of values $q(t)$ and $\Phi q(t)$. Then there are $h_0>0$ and $C$, depending on $E$, $T$, $c_0$, $C_\phi$ and these bounds but not on $\omega$, $h$ or $n$, such that for $0<h\le h_0$ with $h\omega\ge c_0$

$$
\|q_n-q(nh)\|\le C\,h^2\qquad\text{for }0\le nh\le T .
$$

## Context

Mollification removes the resonance instabilities of plain impulse multiple-time-stepping while keeping the geometric structure, allowing outer steps that are large compared with the fast vibrational period in molecular dynamics.

## Depends on

- [Resonance Instability of Impulse Multiple-Time-Step Methods](mts-impulse-resonance-instability.md)

## Proof depends on

None.

## Expansion

Part (i): $\Phi$ is symmetric, so $F=-\nabla_q\bigl(W(\Phi q)\bigr)$, and the step is the composition of half-kicks for this potential with the exact flow of the harmonic part, hence a palindromic composition of exact Hamiltonian flows. For (ii), write the error recursion in two-step form and use the variation-of-constants formula with $\cos(h\Omega)$ and $\mathrm{sinc}(h\Omega)$; the filter bound $|\phi(\xi)|\le C_\phi|\mathrm{sinc}(\xi/2)|$ implies $|\psi(\xi)|\le C_\phi\,\mathrm{sinc}^2(\xi/2)$, which controls the summed oscillatory defects uniformly in $\omega$ through discrete summation-by-parts. Needed sub-lemmas are bounds for the discrete trigonometric Green's function, a local defect estimate for the filtered force under the energy bound, and a discrete Gronwall inequality with $\omega$-independent constants.

## Sources

- B. Garcia-Archilla, J. M. Sanz-Serna, R. D. Skeel, Long-time-step methods for oscillatory differential equations, SIAM J. Sci. Comput. 20 (1998) 930-963. [doi:10.1137/S1064827596313851](https://doi.org/10.1137/S1064827596313851)
- E. Hairer, C. Lubich, G. Wanner, Geometric Numerical Integration, 2nd ed., Springer Series in Computational Mathematics 31 (2006), Chapter XIII. [doi:10.1007/3-540-30666-8](https://doi.org/10.1007/3-540-30666-8)
