# Exponential confinement in the planar planetary three-body problem

Consider the planar Newtonian problem of a star and two planets in the [planetary mass and action convention](planetary-kepler-degeneracy.md). Use the regular planetary symplectic coordinates of Pinzari (8)–(9), (47), (64): the two fast pairs $(\Lambda_i,\lambda_i)$ and the planar eccentricity coordinates $z=(\eta_1,\eta_2,\xi_1,\xi_2)$, with the inclination pair set to zero. Put $\omega_{\rm Kep}=\partial_\Lambda h_{\rm Kep}$.

In the domain (65) of that paper, $a_1\ge a_-$, $a_1/a_2\le\alpha$ and $\varepsilon_-<|z|\le\varepsilon\le\bar\varepsilon$, where $a_-$ and $\varepsilon_-$ denote the lower cutoffs. Both longitudes range over the circle. Theorem 4.1 gives positive constants $\bar\varepsilon,\bar\alpha,\bar\mu,\bar\beta, K_*,a,b,c,d$ with the following estimate for

$$
0<\alpha<\bar\alpha,\qquad 0<\mu<\bar\mu,\qquad
\mu<c(\log\varepsilon^{-1})^{-\bar\beta}.
$$

There is an open set of initial conditions in that domain defined by the following mean-motion exclusions, with $|k|_1=|k_1|+|k_2|$:

$$
|\omega_{\rm Kep}\cdot k|\ge\frac{\mu^{1/4}}{cK},\qquad
k\in\mathbb Z^2,\quad 0<|k|_1\le K,\qquad K=K_*\log\varepsilon^{-1}.
$$

In the near-identity symplectic coordinates of the theorem put $J_i=(\tilde\eta_i^2+\tilde\xi_i^2)/2$ and $\delta=\mu^d\varepsilon$. For motions from this set, for each $i=1,2$,

$$
|\tilde\Lambda_i(t)-\tilde\Lambda_i(0)|\le\delta^b,\qquad
|J_i(t)-J_i(0)|\le\delta^b,\qquad
0\le t\le \delta^{-1}\exp(\delta^{-a}).
$$

## Depends on

- [The missing secular actions in the planetary Kepler Hamiltonian](planetary-kepler-degeneracy.md)
- [Symplectic coordinates](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)

## Proof depends on

- [Steepness of an integrable Hamiltonian](steepness-of-an-integrable-hamiltonian.md), for the reduced integrable truncation, not the Kepler term in all variables.

## Expansion

- Specify the planetary coordinate changes, the cutoffs in (65) and the nonresonant domain of Lemma 4.1. Track the two closeness scales $\mu^{1/12}$ and $\varepsilon^2$ in Theorem 4.1.
- Separate the quadratic secular frequencies from the higher Birkhoff terms. After reduction by angular momentum, record the sixth-order normal form, fast-angle averaging and the three-jet test of Claim 4.2 for the two fast actions and one remaining secular action.
- Track the parameter-dependent steepness bounds in (82) and the smallness test in Appendix D, Theorem D.1. Distinguish this planar estimate from control of the fast actions alone in the properly degenerate problem.

## Sources

- G. Pinzari, [*Aspects of the planetary Birkhoff normal form*](https://arxiv.org/pdf/1310.0181v3#page=28), [Regular and Chaotic Dynamics 18 (2013)](https://doi.org/10.1134/S1560354713060178). In the linked manuscript: §§1.1–1.3, (8)–(9), Theorems 1.3 and B and the discussion on p. 9; (47), p. 25; §4, Theorem 4.1, (64)–(66), pp. 28–29; §§4.1–4.4, Claim 4.1, (72), Lemma 4.1, Claim 4.2 and (81)–(85), pp. 29–35; Appendix D, (96)–(99), p. 41.
