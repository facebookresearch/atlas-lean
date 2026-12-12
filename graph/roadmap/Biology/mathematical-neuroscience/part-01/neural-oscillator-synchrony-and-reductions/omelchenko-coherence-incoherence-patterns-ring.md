# Omelchenko existence and stability of coherence-incoherence patterns on a ring

On a ring of nonlocally coupled phase oscillators, the Ott-Antonsen reduction turns stationary coherence-incoherence patterns into a self-consistency equation for a complex order-parameter profile, and chimera solutions are proved to exist together with a spectral stability criterion.

Let $\partial_t z = i\omega z + \frac{1}{2}\big(e^{-i\alpha} \mathcal G z - e^{i\alpha} \overline{\mathcal G z}\, z^2\big)$ on the circle $x \in [-\pi, \pi)$, where $z(x,t)$ is the local Ott-Antonsen order parameter with $|z| \le 1$, $(\mathcal G z)(x) = \int_{-\pi}^{\pi} G(x - y) z(y)\, dy$ with an even, continuous, non-constant kernel $G$, and phase lag $\alpha \in (0, \pi/2)$. For a rotating wave $z = a(x) e^{i\Omega t}$ write $\nu = \Omega - \omega$, assumed nonzero, and $w = e^{-i\alpha}\mathcal G a$.

**Theorem (Omel'chenko, 2013).** Under the hypotheses above, rotating-wave solutions $z(x,t) = a(x) e^{i\Omega t}$ with $|a| \le 1$ are exactly the solutions of the self-consistency equation

$$
i(\Omega - \omega)\, a(x) = \frac{1}{2}\Big(e^{-i\alpha} (\mathcal G a)(x) - e^{i\alpha}\, \overline{(\mathcal G a)(x)}\, a(x)^2\Big) \qquad (x \in [-\pi, \pi)) ,
$$

For $\nu \ne 0$ this equation is solved pointwise in terms of $w(x)$: where $w(x) = 0$ it forces $a(x) = 0$; where $0 < |w(x)| < |\nu|$ it has exactly one root in the open disk, $a = i\big(-\nu + \operatorname{sgn}(\nu)\sqrt{\nu^2 - |w|^2}\big)/\overline{w}$, with $|a| < 1$; and where $|w(x)| > |\nu|$ it has two roots, $a_\pm = \big(-i\nu \pm \sqrt{|w|^2 - \nu^2}\big)/\overline{w}$, both of modulus one, which coincide when $|w| = |\nu|$. The statements below concern rotating waves that use the root $a_+$ on their coherent set, the branch that is linearly stable for the local phase dynamics; waves using $a_-$ also solve the equation (for instance $a \equiv 1$ is an $a_+$ solution for the kernel $G$ and an $a_-$ solution for $-G$), and at $|w| = |\nu|$ the root is non-hyperbolic. A chimera is a solution for which both the coherent set $\{|w| \ge |\nu|\}$ and the incoherent set $\{|w| < |\nu|\}$ have positive measure; such solutions on the $a_+$ branch bifurcate from the coherent and travelling-wave states for suitable $(\alpha, G)$, and their linear stability is decided by an explicit spectral problem with continuous and point spectrum. The degenerate case $\nu = 0$ is excluded.

## Depends on

None.

## Proof depends on

- [Ott–Antonsen invariant manifold for globally coupled phase oscillators](../../coupled-oscillators/ott-antonsen-invariant-manifold-for-globally-coupled-phase-oscillators.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ott-Antonsen reduction of the nonlocally coupled ring.
2. Self-consistency equation for stationary profiles and its solution branches.
3. Spectral stability analysis of the chimera solutions.

## Sources

- [O. E. Omel'chenko, *Coherence-incoherence patterns in a ring of non-locally coupled phase oscillators*, Nonlinearity 26 (2013), 2469-2498](https://doi.org/10.1088/0951-7715/26/9/2469)
