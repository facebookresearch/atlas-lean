# Raphael-Schweyer theorem on stable chemotactic blow-up dynamics for the critical Patlak-Keller-Segel system

For the two-dimensional parabolic–elliptic Patlak–Keller–Segel system there is a set of radial data close to the ground state $Q$, with mass slightly above $8\pi$, whose solutions blow up in finite time by concentrating $Q$ at the rate $\lambda(t) = \sqrt{T-t}\,e^{-\sqrt{\lvert\log(T-t)\rvert/2} + O(1)}$; this dynamics is stable.

Consider, in the radial setting of the source, $\partial_t u = \nabla\cdot(\nabla u + u\nabla\phi_u)$ on $\mathbb{R}^2$ with $\phi_u = \frac{1}{2\pi}\log\lvert\cdot\rvert * u$ and $u_0 > 0$. Let $Q(x) = 8/(1 + \lvert x\rvert^2)^2$, the radial stationary solution of mass $8\pi$. Define the weighted norms $\lVert\varepsilon\rVert_{L^2_Q}^2 = \int_{\mathbb{R}^2} \varepsilon^2/Q\,dx$, $\lVert\varepsilon\rVert_{H^2_Q} = \lVert\Delta\varepsilon\rVert_{L^2_Q} + \lVert\nabla\varepsilon/(1 + \lvert x\rvert)\rVert_{L^2_Q} + \lVert\varepsilon\rVert_{L^2}$, whose last term is the unweighted $L^2(\mathbb{R}^2)$ norm, and the energy norm $\lVert\varepsilon\rVert_E = \lVert\varepsilon\rVert_{H^2_Q} + \lVert\varepsilon\rVert_{L^1}$, with $E$ the corresponding space.

**Theorem (Raphaël–Schweyer 2014).** Under the hypotheses above there is a set of radial initial data $u_0 = Q + \varepsilon_0 \in E$ with $u_0 > 0$ and $\lVert\varepsilon_0\rVert_E \ll 1$ such that the solution $u \in C([0, T), E)$ satisfies: (i) $8\pi < \int u_0 < 8\pi + \alpha^*$, where $\alpha^* > 0$ can be chosen arbitrarily small; (ii) $u$ blows up in finite time $0 < T < \infty$; (iii) for all $t \in [0, T)$, $u(t, x) = \lambda(t)^{-2}(Q + \varepsilon)(t, x/\lambda(t))$ with $\lVert\varepsilon(t)\rVert_{H^2_Q} \to 0$ as $t \to T$ and

$$
\lambda(t) = \sqrt{T - t}\ \exp\left( -\sqrt{\frac{\lvert\log(T - t)\rvert}{2}} + O(1) \right) \qquad (t \to T) ;
$$

(iv) this blow-up dynamics is stable: every radial $v_0 > 0$ with $\lVert v_0 - u_0\rVert_E < \epsilon(u_0)$ leads to a solution with the same properties. Since mass is conserved, $\int\varepsilon(t) = \int u_0 - 8\pi > 0$ for all $t < T$: the convergence $\lVert\varepsilon(t)\rVert_{H^2_Q} \to 0$ concerns the weighted derivatives and the unweighted $L^2$ norm only, which do not control $\int\varepsilon$, and it does not hold in the energy norm $\lVert\cdot\rVert_E$, which contains $\lVert\varepsilon\rVert_{L^1}$. This is Theorem 1.1 of the source, Eqs. (1.7)–(1.11); it does not assert that every radial datum near $Q$ with slightly supercritical mass follows this regime, and other blow-up regimes may exist. It proves the stability of the collapse regime constructed earlier by Herrero and Velázquez, and the blow-up itself is consistent with the general supercritical blow-up above mass $8\pi$.

## Depends on

None.

## Proof depends on

- [Mass conservation and free-energy dissipation in Keller–Segel](../../../../Biology/pattern-formation/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/keller-segel-mass-conservation-and-free-energy.md)
- [Supercritical finite-time blow-up above the 8pi mass threshold](../../../../Biology/pattern-formation/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/keller-segel-supercritical-finite-time-blow-up.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ground state Q of mass 8 pi, its linearized operator and the weighted energy space
2. Modulation theory with a refined approximate profile and the log-corrected scaling law for lambda(t)
3. Energy estimates in weighted norms giving finite-time blow-up and stability under small radial perturbations

## Sources

- [P. Raphaël and R. Schweyer, *On the stability of critical chemotactic aggregation*, Math. Ann. 359 (2014), 267-377, Theorem 1.1 and Eqs. (1.7)-(1.11)](https://doi.org/10.1007/s00208-013-1002-6)
