# Ring-road Optimal Velocity model and string-instability onset of stop-and-go waves

In the $N$-vehicle Bando Optimal Velocity car-following model on a periodic ring road of length $L$, the uniform equilibrium flow at spacing $h^* = L/N$ is linearly unstable to stop-and-go phantom jam waves whenever $V'(h^*) > \alpha / (2 \cos^2(\pi / N))$, and asymptotically for large $N$ whenever $V'(h^*) > \alpha / 2$.

Let $N \ge 3$, $L > 0$, $\alpha > 0$ (driver sensitivity), and let $V \in C^1((0, \infty); [0, v_{\max}])$ be a nondecreasing optimal-velocity function. Consider $N$ identical vehicles ordered cyclically on the ring $\mathbb{R} / L\mathbb{Z}$ with headways $h_i(t) = x_{i+1}(t) - x_i(t)$ (index $N + 1 \equiv 1$, $\sum_{i=1}^N h_i = L$) obeying the **Bando Optimal Velocity (OV) model**:

$$
\ddot{x}_i(t) = \alpha\bigl(V(h_i(t)) - \dot{x}_i(t)\bigr) \qquad (1 \le i \le N).
$$

Linearizing around the uniform equilibrium flow $h_i^* = h^* := L/N$, $v_i^* = V(h^*)$ and projecting onto the discrete Fourier modes $e^{2\pi i k j / N}$ ($k = 1, \dots, N - 1$) produces the $N - 1$ quadratic characteristic equations

$$
\mu^2 + \alpha\, \mu - \alpha\, V'(h^*)\bigl(e^{2\pi i k / N} - 1\bigr) = 0.
$$

Evaluating $\operatorname{Re}(\mu) > 0$ yields the exact stability threshold: the $k$-th oscillatory mode has strictly positive growth rate $\operatorname{Re}(\mu) > 0$ if and only if

$$
V'(h^*) > \frac{\alpha}{2\, \cos^2(\pi k / N)}.
$$

In particular, the uniform ring-road equilibrium is linearly unstable to long-wavelength stop-and-go waves (phantom traffic jams without bottlenecks) if and only if $V'(h^*) > \alpha / (2 \cos^2(\pi / N))$ (approaching the classic string-instability criterion $V'(h^*) > \alpha / 2$ as $N \to \infty$).

## Depends on

- [Local asymptotic stability of the origin for a vector field](../../nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stable.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Proof depends on

- [Local asymptotic stability of the origin for a vector field](../../nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stable.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Sources

- [M. Bando, K. Hasebe, A. Nakayama, A. Shibata, and Y. Sugiyama, Dynamical model of traffic congestion and numerical simulation, *Phys. Rev. E* 51 (1995), 1035–1042](https://doi.org/10.1103/PhysRevE.51.1035), Sections II–III, eq. (3.7).
- [Y. Sugiyama, M. Fukui, M. Kikuchi, K. Hasebe, A. Nakayama, K. Nishinari, S. Tadaki, and S. Yukawa, Traffic jams without bottlenecks—experimental evidence for the physical mechanism of the formation of a jam, *New J. Phys.* 10 (2008), 033001](https://doi.org/10.1088/1367-2630/10/3/033001), Section 2.
