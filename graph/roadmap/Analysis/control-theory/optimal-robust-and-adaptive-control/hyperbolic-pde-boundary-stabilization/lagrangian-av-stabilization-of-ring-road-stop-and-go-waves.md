# Stabilization of ring-road stop-and-go traffic waves by a single Lagrangian autonomous vehicle

Replacing a single human-driven vehicle on an unstable $N$-vehicle ring road with one feedback-controlled autonomous vehicle renders every non-zero oscillatory mode stabilizable and exponentially damps stop-and-go traffic waves.

Consider an $N$-vehicle ring road ($N \ge 3$, length $L > 0$, equilibrium headway $h^* = L/N$) in which vehicles $1, \dots, N - 1$ follow an unstable homogeneous car-following law (such as the Bando Optimal Velocity–Follow-the-Leader model $\ddot{x}_i = \alpha(V(h_i) - \dot{x}_i) + \beta \dot{h}_i$ with $\alpha_1 := \alpha V'(h^*) > 0$, $\alpha_2 := \alpha + \beta > 0$, $\alpha_3 := \beta \ge 0$ violating string stability $\alpha_2^2 - \alpha_3^2 - 2\alpha_1 < 0$), while vehicle $N$ is a **Lagrangian autonomous vehicle (AV)** with scalar acceleration input $u(t)$:

$$
\ddot{x}_N(t) = u(t).
$$

Linearizing in headway and velocity perturbations $(\tilde{h}_1, \tilde{v}_1, \dots, \tilde{h}_N, \tilde{v}_N) \in \mathbb{R}^{2N}$ (subject to the single conserved ring-length constraint $\sum_{i=1}^N \tilde{h}_i = 0$, which accounts for one uncontrollable zero eigenvalue):

1. (**Stabilizability by a single AV.**) Under the non-degeneracy condition $\alpha_1 \ne \alpha_2 \alpha_3 - \alpha_3^2$ (in particular whenever $\alpha_1 > 0$ and $\alpha_3 = 0$), every nonzero eigenvalue of the linearized $N$-vehicle ring-road system is controllable from the single scalar input $u$ of vehicle $N$, and the zero-mean subspace $\{\sum_i \tilde{h}_i = 0\}$ is completely controllable (Zheng–Wang–Li 2020, Theorem 1).
2. (**Exponential damping of stop-and-go waves.**) Consequently, linear state feedback (and explicit local headway–velocity feedback or optimal $H_2$ control implemented on the single AV) places all non-zero closed-loop poles strictly in the open left half-plane, locally exponentially stabilizing the uniform traffic equilibrium and dissipating stop-and-go phantom jams across all $N$ vehicles (Cui–Seibold–Stern–Work 2017; Stern et al. 2018; Zheng–Wang–Li 2020).

## Depends on

- [Ring-road Optimal Velocity model and string-instability onset of stop-and-go waves](ring-road-optimal-velocity-stop-and-go-instability.md)
- [Stabilisability by continuous stationary feedback](../../nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stabilizable.md)

## Proof depends on

- [Ring-road Optimal Velocity model and string-instability onset of stop-and-go waves](ring-road-optimal-velocity-stop-and-go-instability.md)
- [Stabilisability by continuous stationary feedback](../../nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stabilizable.md)

## Sources

- [Y. Zheng, J. Wang, and K. Li, Smoothing traffic flow via control of autonomous vehicles, *IEEE Internet Things J.* 7 (2020), 3882–3896](https://doi.org/10.1109/JIOT.2020.2966506), Sections III–IV, Theorems 1 and 2.
- [S. Cui, B. Seibold, R. Stern, and D. B. Work, Stabilizing traffic flow via a single autonomous vehicle: possibilities and limitations, *2017 IEEE Intelligent Vehicles Symposium (IV)* (2017), 1336–1341](https://doi.org/10.1109/IVS.2017.7995897), Section III.
- [R. E. Stern, S. Cui, M. L. Delle Monache, R. Bhadani, M. Bunting, M. Churchill, et al., Dissipation of stop-and-go waves via control of autonomous vehicles: Field experiments, *Transp. Res. Part C* 89 (2018), 205–221](https://doi.org/10.1016/j.trc.2018.02.005), Sections 2–3.
