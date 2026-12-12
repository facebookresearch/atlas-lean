# Morse Oscillator Exact Bound-State Spectrum

The Morse oscillator has finitely many bound states, indexed by integers below an explicit threshold, with energies given exactly by a quadratic in the vibrational quantum number and eigenfunctions given by associated Laguerre polynomials.

Let $m, D_e, a > 0$ and $r_e \in \mathbb{R}$, and consider on $L^2(\mathbb{R})$ the self-adjoint operator

$$
H = -\frac{\hbar^2}{2m}\frac{d^2}{dr^2} + D_e\left(1 - e^{-a(r - r_e)}\right)^2 .
$$

Set $\lambda = \sqrt{2mD_e}/(a\hbar)$ and $\omega = a\sqrt{2D_e/m}$. The essential spectrum of $H$ is $[D_e, \infty)$, and the eigenvalues of $H$ below $D_e$ are exactly

$$
E_v = \hbar\omega\left(v + \tfrac12\right) - \frac{\left[\hbar\omega\left(v + \tfrac12\right)\right]^2}{4D_e} = D_e\left[1 - \left(1 - \frac{v + \frac12}{\lambda}\right)^2\right],
$$

for the integers $v$ with $0 \le v < \lambda - \tfrac12$; in particular there is no bound state when $\lambda \le \tfrac12$. Each eigenvalue is simple, with eigenfunction

$$
\psi_v(r) \propto z^{\lambda - v - 1/2} e^{-z/2} L_v^{(2\lambda - 2v - 1)}(z), \qquad z = 2\lambda e^{-a(r - r_e)},
$$

where $L_v^{(\alpha)}$ is the generalized Laguerre polynomial.

## Context

The Morse potential is the canonical exactly solvable anharmonic model of a chemical bond, reproducing bond dissociation, the anharmonicity constant $\omega_e x_e = \hbar\omega^2/(4D_e)$ in frequency units, and a finite vibrational ladder. It is the reference model for diatomic vibrational analysis and for algebraic and supersymmetric methods.

## Depends on

None.

## Proof depends on

None.

## Expansion

The substitution $z = 2\lambda e^{-a(r-r_e)}$ maps $\mathbb{R}$ to $(0,\infty)$ and, with $\psi = z^{s} e^{-z/2} w(z)$ and $s = \sqrt{2m(D_e - E)}/(a\hbar)$, reduces the eigenvalue equation to Kummer's confluent hypergeometric equation. Square integrability as $z \to \infty$ forces termination of the Kummer series, $w = L_v^{(2s)}$, and square integrability as $z \to 0$ requires $s > 0$; termination gives $s = \lambda - v - \tfrac12$, hence the energy formula and the condition $v < \lambda - \tfrac12$. Completeness of the list follows because every $L^2$ eigenfunction below $D_e$ must be the recessive solution at both ends. The essential spectrum follows from the limits $V \to D_e$ at $+\infty$ and $V \to +\infty$ at $-\infty$. Prerequisites: Kummer functions and their asymptotics, generalized Laguerre polynomials, limit-point classification at both ends, and the essential-spectrum theorem for potentials with limits.

## Sources

- P. M. Morse, Diatomic Molecules According to the Wave Mechanics. II. Vibrational Levels, Phys. Rev. 34, 57-64 (1929), [doi:10.1103/PhysRev.34.57](https://doi.org/10.1103/PhysRev.34.57)
