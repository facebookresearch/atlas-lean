# Rinzel's slow–fast bursting classification and Terman's chaotic transition theorem

This node covers J. Rinzel's geometric singular-perturbation classification of neuronal bursting (1987) and D. Terman's theorem (1991, 1992) proving the existence of Smale-horseshoe chaos during the transition from bursting to continuous spiking. Consider a slow–fast excitable cell ODE $\dot{x} = f(x, y)$, $\dot{y} = \varepsilon\, g(x, y)$ ($0 < \varepsilon \ll 1$) where $x \in \mathbb{R}^2$ (or $\mathbb{R}^3$) represents fast membrane voltage and gating variables and $y \in \mathbb{R}$ (or $\mathbb{R}^2$) represents slow calcium/adaptation variables.

1. *Rinzel's classification* (1987): Treating $y$ as a bifurcation parameter of the fast subsystem $\dot{x} = f(x, y)$ classifies bursting oscillations by the pair of bifurcations that initiate and terminate the active spiking phase—specifically *square-wave* (fold / homoclinic), *parabolic* (SNIC / SNIC with two slow variables), and *elliptic* (subcritical Hopf / fold of limit cycles).
2. *Terman's chaotic transition theorem* (1991, 1992): In square-wave bursters (such as pancreatic $\beta$-cells and Hindmarsh–Rose neurons), as a parameter moves from bursting toward continuous tonic spiking across the fast-subsystem homoclinic bifurcation, the induced 1D return map develops steep folded return branches containing transverse homoclinic intersections and invariant Cantor sets conjugate to a Smale horseshoe (chaotic spike-adding transitions).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Slow–fast decomposition $\dot{x} = f(x, y), \dot{y} = \varepsilon g(x, y)$ and Rinzel's formal topological taxonomy of square-wave, parabolic, and elliptic bursting by fast-subsystem bifurcation pairs.
2. Construction of the singular bursting orbit and rigorous persistence of periodic square-wave bursting for small $\varepsilon > 0$ via Fenichel geometric singular perturbation theory.
3. Terman's return-map analysis near the fast-subsystem homoclinic curve proving period-doubling / spike-adding cascades and existence of Smale-horseshoe chaos during the bursting-to-spiking transition.

## Sources

- J. Rinzel, "A formal classification of bursting mechanisms in excitable systems", in *Mathematical Topics in Population Biology, Morphogenesis and Neurosciences*, Lecture Notes in Biomathematics, Vol. 71, Springer, Berlin, 1987, 267–281.
- D. Terman, "Chaotic spikes arising from a model of bursting in excitable membranes", *SIAM Journal on Applied Mathematics* 51 (1991), 1418–1450, doi:10.1137/0151071.
- D. Terman, "The transition from bursting to continuous spiking in excitable membrane models", *Journal of Nonlinear Science* 2 (1992), 135–182.
