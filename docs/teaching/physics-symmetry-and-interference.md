# Reading guide: symmetry, conservation and quantum interference

Three topics, each with precise statements, primary literature and the status of every page: Noether's theorem in finite-dimensional mechanics, the Aharonov–Bohm effect, and the Bell, CHSH and Tsirelson inequalities. Planned pages state their results precisely and are not yet linked to Lean; existing references are related library material, not proofs of the planned statements.

## Noether's theorem in mechanics

Noether (1918) showed that each continuous symmetry of an action yields a conservation law. For a $C^2$ Lagrangian $L(t, q, \dot q)$ on an open set of $\mathbb{R}^n$, if a vector field $\xi$ leaves $L$ invariant up to the time derivative of a boundary term $F(t, q)$, then $\partial_{\dot q} L \cdot \xi - F$ is constant on solutions.

| Page | Statement | Status |
|---|---|---|
| [Noether charge](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/noether-symmetries-and-conservation/noether-point-symmetry-charge.md) | point symmetries with boundary term; Galilean boost example | planned theorem |
| [Energy function](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/noether-symmetries-and-conservation/energy-function-conservation.md) | $dh/dt = -\partial_t L$ for $h = \dot q \cdot \partial_{\dot q} L - L$ | planned theorem |
| [Angular momentum](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/noether-symmetries-and-conservation/angular-momentum-from-rotation-invariance.md) | rotation-invariant $N$-body systems conserve $\sum_i m_i x_i \times \dot x_i$ | planned theorem |

Existing library material:

- [PhyslibAlpha moment map](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/MomentMap/Basic.lean): Souriau's moment map and the Hamiltonian Noether theorem (`AffineSymplecticAction.noether`, `noether_const`) for affine symplectic actions on a symplectic vector space.
- [Physlib total-derivative equivalence](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Lagrangian/TotalDerivativeEquivalence.lean): adding a total time derivative to $L$ leaves the Euler–Lagrange equations unchanged, the reason for the boundary term $F$.
- [Physlib harmonic oscillator](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/HarmonicOscillator/Basic.lean) and [simple pendulum](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Basic.lean): energy conservation for these specific systems.
- [PhyslibAlpha central-force conserved quantities](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/ConservedQuantities.lean): single-particle angular momentum in Hamiltonian form.
- [PhyslibAlpha Dirac current](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Particles/QED/CurrentCoupling.lean): the field-theory Noether identity for the $U(1)$ current.

Deferred: the general Lagrangian Noether theorem on manifolds (tangent bundles and flows), Noether's second theorem for infinite-dimensional symmetry groups, and the converse direction.

## The Aharonov–Bohm effect

Aharonov and Bohm (1959), anticipated by Ehrenberg and Siday (1949), predicted that electrons passing on either side of a solenoid of flux $\Phi$ that they never enter acquire relative phase $e^{iq\Phi/\hbar}$, although the magnetic field and hence the Lorentz force vanish along both paths. The phase is the holonomy of the vector potential (Wu and Yang 1975): gauge invariant, determined only modulo $2\pi\hbar/q$, and invisible to any local field measurement in the field-free region. Tonomura and coworkers (1986) confirmed it with a fully shielded toroidal magnet.

| Page | Statement | Status |
|---|---|---|
| [Aharonov–Bohm phase](../../blueprint/roadmap/Physics/quantum-theory-and-statistics/symmetry-and-interference/aharonov-bohm-phase.md) | homotopy and gauge invariance of $e^{\frac{iq}{\hbar}\int A}$; $\oint A = n\Phi$ by Stokes for the full-space potential only; two-path phase under a stated model assumption; no local force | planned theorem |
| [Ring spectrum](../../blueprint/roadmap/Physics/quantum-theory-and-statistics/symmetry-and-interference/aharonov-bohm-ring-spectrum.md) | $E_n = \frac{\hbar^2}{2mR^2}(n - \frac{q\Phi}{2\pi\hbar})^2$, periodic in $\Phi$ with period $2\pi\hbar/q$ (Byers and Yang 1961) | planned theorem |

Existing library material: [Physlib gauge transformations](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean) of the electromagnetic potential. Deferred: the exact Aharonov–Bohm scattering solution and the self-adjoint extensions of the Hamiltonian outside a point flux line.

## Bell, CHSH and Tsirelson

| Result | Statement | Where |
|---|---|---|
| Bell (1964) | with perfect anticorrelation, $\lvert P(a,b) - P(a,c)\rvert \le 1 + P(b,c)$; violated by $-a \cdot b$ | [planned theorem](../../blueprint/roadmap/QuantumInformation/quantum-foundations/states-and-measurements-on-operator-algebras/bell-1964-inequality.md) |
| CHSH (1969) | without perfect correlation, the CHSH combination is at most $2$ for local models | Mathlib [`CHSH_inequality_of_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CHSH.lean) (CHSH tuples in a commutative ordered $\ast$-ring); game form, classical value $3/4$: [planned, still to break down](../../blueprint/roadmap/QuantumInformation/quantum-foundations/the-chsh-game/classical-and-entangled-values-of-the-chsh-game.md) |
| Tsirelson (1980), bound | quantum CHSH value at most $2\sqrt 2$ | Mathlib [`tsirelson_inequality`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CHSH.lean) (CHSH tuples in an ordered $\ast$-algebra); version for states and contractions: [planned theorem](../../blueprint/roadmap/QuantumInformation/quantum-foundations/states-and-measurements-on-operator-algebras/tsirelson-inequality-for-states.md) |
| Tsirelson (1980), attainment | explicit $4 \times 4$ CHSH tuple with eigenvalue $2\sqrt 2$ | [Tsirelson's bound is attained](../../blueprint/roadmap/QuantumInformation/quantum-foundations/tsirelson-bound-tight.md), linked to [MathlibExt `tsirelson_bound_tight`](../../MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean) |

No new CHSH page is added; the Bell page links these. The singlet correlation $-a \cdot b$ is cited, not proved.

## Literature

- E. Noether, "Invariante Variationsprobleme", Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1918, 235–257, https://eudml.org/doc/59024; English translation by M. A. Tavel, Transport Theory and Statistical Physics 1 (1971), 186–207, https://doi.org/10.1080/00411457108231446
- Y. Kosmann-Schwarzbach, *The Noether Theorems*, Springer, 2011. https://doi.org/10.1007/978-0-387-87868-3
- Y. Aharonov and D. Bohm, Physical Review 115 (1959), 485–491. https://doi.org/10.1103/PhysRev.115.485
- W. Ehrenberg and R. E. Siday, Proceedings of the Physical Society B 62 (1949), 8–21. https://doi.org/10.1088/0370-1301/62/1/303
- T. T. Wu and C. N. Yang, Physical Review D 12 (1975), 3845–3857. https://doi.org/10.1103/PhysRevD.12.3845
- A. Tonomura et al., Physical Review Letters 56 (1986), 792–795. https://doi.org/10.1103/PhysRevLett.56.792
- N. Byers and C. N. Yang, Physical Review Letters 7 (1961), 46–49. https://doi.org/10.1103/PhysRevLett.7.46
- J. S. Bell, Physics Physique Fizika 1 (1964), 195–200. https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195
- J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, Physical Review Letters 23 (1969), 880–884. https://doi.org/10.1103/PhysRevLett.23.880
- B. S. Cirel'son (Tsirelson), Letters in Mathematical Physics 4 (1980), 93–100. https://doi.org/10.1007/BF00417500
