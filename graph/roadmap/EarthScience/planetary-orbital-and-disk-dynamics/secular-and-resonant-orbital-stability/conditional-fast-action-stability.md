# Conditional stability of the fast actions in a properly degenerate system

Let $I\in\mathbb R^{n_1}$ and $\varphi\in\mathbb T^{n_1}$ be action–angle variables and $(p,q)\in\mathbb R^{2n_2}$ additional canonical pairs. In the real-analytic planetary setting, consider

$$
H(I,\varphi,p,q)=H_0(I)+\mu P(I,\varphi,p,q).
$$

Assume steepness in the $I$ variables, **not** in all the momenta. Nekhoroshev's estimate for the fast actions, as stated in Theorem 1.3 of Pinzari's paper, is conditional: there are $a,b,C,\mu_0>0$ such that for $0<\mu<\mu_0$, if the slow pair stays in the projection of the phase domain onto the $(p,q)$ coordinates for the whole interval $[0,T_0]$, then

$$
\|I(t)-I(0)\|\le\tfrac{C}{2}\mu^b\quad(0\le t\le T_0),\qquad
T_0=\frac{1}{C\mu}\exp\!\left(\frac{1}{C\mu^a}\right).
$$

For the planetary split the fast actions are $I=\Lambda$ and $H_0=h_{\rm Kep}$. The conclusion controls the semi-major-axis actions; it does not give the same drift bound for the secular pairs.

## Depends on

- [The planetary Kepler Hamiltonian and its secular variables](planetary-kepler-degeneracy.md)
- [Steepness of an integrable Hamiltonian](steepness-of-an-integrable-hamiltonian.md) in the fast variables.
- [Hamiltonian vector field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)

## Proof depends on

None.

## Expansion

- Specify the complex action, angle and secular domains of Appendix D, including the domain margin for the initial actions, the steepness parameters and the norm of the perturbation derivatives in (96).
- Separate the conditional estimate from the planetary check of (11) using conservation of the angular momentum component normal to the reference plane. Track which planet configurations stay in the coordinate domain.
- Keep the bound on fast actions distinct from [confinement also involving secular actions](planar-planetary-exponential-confinement.md).

## Sources

- N. N. Nekhoroshev, [*An exponential estimate of the time of stability of nearly-integrable Hamiltonian systems*](https://doi.org/10.1070/RM1977v032n06ABEH003859), Russian Mathematical Surveys 32 (1977), no. 6, pp. 1–65 (not read; unverified).
- N. N. Nekhoroshev, *An exponential estimate of the time of stability of nearly-integrable Hamiltonian systems. II*, Trudy Seminara imeni I. G. Petrovskogo 5 (1979), pp. 5–50 (not read; unverified).
- G. Pinzari, [*Aspects of the planetary Birkhoff normal form*](https://arxiv.org/pdf/1310.0181v3#page=7), [Regular and Chaotic Dynamics 18 (2013)](https://doi.org/10.1134/S1560354713060178). In the linked manuscript see §1.1, (2)–(4), §1.2(b), Theorem 1.3, (11), footnote 5 and the following discussion, pp. 7–8; Appendix D, Theorem D.1, (96)–(99), pp. 40–41. Pinzari attributes the estimate to Nekhoroshev in references [32] and [33].
