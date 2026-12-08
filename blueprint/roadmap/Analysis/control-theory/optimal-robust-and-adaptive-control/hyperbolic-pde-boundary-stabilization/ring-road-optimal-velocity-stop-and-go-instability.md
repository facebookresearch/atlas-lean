# Ring-road Optimal Velocity model and string-instability onset of stop-and-go waves

In the `$N$`-vehicle Bando Optimal Velocity car-following model on a periodic ring road of length `$L$`, the uniform relative equilibrium flow at spacing `$h^* = L/N$` is linearly unstable to stop-and-go phantom jam waves whenever `$V'(h^*) > \alpha / (2 \cos^2(\pi / N))$`, and, with the headway and slope fixed while the road length scales with the vehicle count, asymptotically for large `$N$` whenever `$V'(h^*) > \alpha / 2$`. Linear instability here means a strictly positive-real-part eigenvalue on the fixed-length tangent space, rather than existence of a nonlinear stop-and-go wave.

Let `$N \ge 3$`, `$L > 0$`, `$\alpha > 0$` (driver sensitivity), `$v_{\max} \ge 0$`, and let `$V \in C^1((0, \infty); [0, v_{\max}])$` be a nondecreasing optimal-velocity function. It is represented by a function on `$\mathbb{R}$` whose values outside positive headways are unrestricted. Consider `$N$` identical vehicles ordered cyclically on the ring `$\mathbb{R} / L\mathbb{Z}$`, represented by positive headways `$h_i$` and velocities `$v_i$` (index `$N + 1 \equiv 1$`, `$\sum_{i=1}^N h_i = L$`) obeying the **Bando Optimal Velocity (OV) model** in headway and velocity coordinates:

$$
\dot h_i(t) = v_{i+1}(t)-v_i(t), \qquad
\dot v_i(t) = \alpha\bigl(V(h_i(t))-v_i(t)\bigr)
\qquad (1 \le i \le N).
$$

The headway component of this vector field sums to zero at every ambient state. The uniform flow has `$h^*=L/N>0$`, `$v^*=V(h^*)\in[0,v_{\max}]$`, and is stationary in headway and velocity coordinates.

Linearizing around the uniform equilibrium flow `$h_i^* = h^* := L/N$`, `$v_i^* = V(h^*)$` and projecting onto the discrete Fourier modes `$e^{2\pi i k j / N}$` (`$k = 1, \dots, N - 1$`) produces the `$N - 1$` quadratic characteristic equations

$$
\mu^2 + \alpha\, \mu - \alpha\, V'(h^*)\bigl(e^{2\pi i k / N} - 1\bigr) = 0.
$$

Writing `$\beta=V'(h^*)\ge0$`, the derivative acts on headway and velocity deviations `$(u,w)$` as `$(w_{i+1}-w_i,\alpha(\beta u_i-w_i))$`. The nonzero Fourier modes have zero total headway deviation. Each characteristic root is exactly an eigenvalue carried by a Fourier-mode vector `$(a e^{2\pi i k j/N},b e^{2\pi i k j/N})$` with `$(a,b)\ne(0,0)$`.

Evaluating `$\operatorname{Re}(\mu) > 0$` yields the exact stability threshold: the `$k$`-th mode has strictly positive growth rate `$\operatorname{Re}(\mu) > 0$` if and only if

$$
2\,V'(h^*)\,\cos^2(\pi k/N)>\alpha.
$$

When `$\cos(\pi k/N)\ne0$`, this is equivalently

$$
V'(h^*) > \frac{\alpha}{2\,\cos^2(\pi k/N)}.
$$

For even `$N$`, the midpoint mode `$k=N/2$` has no root with strictly positive real part.

In particular, the uniform ring-road equilibrium is linearly unstable to long-wavelength stop-and-go waves (phantom traffic jams without bottlenecks, in the linear spectral sense) if and only if `$V'(h^*) > \alpha / (2 \cos^2(\pi / N))$` (approaching the string-instability criterion `$V'(h^*) > \alpha / 2$` as `$N \to \infty$`). Ring instability is equivalent to the existence of an unstable nonzero Fourier mode.

The threshold sequence `$\alpha/(2\cos^2(\pi/M))$` tends to `$\alpha/2$` as `$M\to\infty$`. For the fixed slope `$\beta=V'(h^*)>\alpha/2$`, the first mode and the ring linearization are unstable for all sufficiently large `$M\ge3$`; this comparison keeps `$h^*$` fixed and uses road lengths `$L_M=Mh^*$`. No nonlinear wave-existence claim or asymptotic-stability claim at threshold equality is made.

## Expansion

Statement prerequisites:

- [Local asymptotic stability of the origin for a vector field](../../nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stable.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

Proof prerequisites:

- [Local asymptotic stability of the origin for a vector field](../../nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stable.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Sources

- [M. Bando, K. Hasebe, A. Nakayama, A. Shibata, and Y. Sugiyama, Dynamical model of traffic congestion and numerical simulation, *Phys. Rev. E* 51 (1995), 1035–1042](https://doi.org/10.1103/PhysRevE.51.1035), Sections II–III, eq. (3.7).
- [Y. Sugiyama, M. Fukui, M. Kikuchi, K. Hasebe, A. Nakayama, K. Nishinari, S. Tadaki, and S. Yukawa, Traffic jams without bottlenecks—experimental evidence for the physical mechanism of the formation of a jam, *New J. Phys.* 10 (2008), 033001](https://doi.org/10.1088/1367-2630/10/3/033001), Section 2.
