# Linearized delay-stability condition for Kelly rate control

Propagation delays in congestion feedback can destabilize rate control even when the delay-free Lyapunov system is globally stable; for linearized delayed Kelly rate control, keeping every route's dimensionless gain–delay product below $\pi/2$ ensures local asymptotic stability.

Consider first the scalar delayed feedback equation $\dot{y}(t) = -\alpha\, y(t - \tau)$ with gain $\alpha > 0$ and round-trip delay $\tau > 0$. More generally, consider the delayed primal [Kelly rate-control](kelly-primal-congestion-control-stability.md) system on a network with routing matrix $A$, equilibrium rates $\bar{x}_r > 0$, equilibrium link loads $\bar{y}_j = \sum_{s : j \in s} \bar{x}_s$, smooth increasing link prices $p_j$, route gains $\kappa_r > 0$, and heterogeneous round-trip delays $T_r = T_{jr} + T_{rj} > 0$, whose linearized perturbation satisfies

$$
\dot{z}_r(t) = -\kappa_r \bar{x}_r \sum_{j \in r} p_j'(\bar{y}_j) \sum_{s : j \in s} z_s(t - T_{js} - T_{rj}) - \kappa_r \bar{q}_r z_r(t - T_r),
$$

where $\bar{q}_r = \sum_{j \in r} p_j(\bar{y}_j)$.

**Theorem (Delay-Stability Threshold — Johari and Tan; Massoulié; Srikant).**

**1. Scalar exact threshold.** Every root $s \in \mathbb{C}$ of the characteristic quasipolynomial $s + \alpha e^{-s\tau} = 0$ ($\alpha, \tau > 0$) has strictly negative real part ($\mathrm{Re}(s) < 0$) if and only if

$$
\alpha \tau < \frac{\pi}{2},
$$

with a Hopf bifurcation (purely imaginary eigenvalues $s = \pm i \pi / (2\tau)$) at $\alpha \tau = \pi / 2$.

**2. Network sufficient condition (Massoulié, 2002; Srikant, Section 6.1).** For the linearized delayed primal Kelly network with arbitrary heterogeneous round-trip delays $T_r > 0$, if every route $r \in R$ satisfies the dimensionless gain–delay bound

$$
\kappa_r T_r \sum_{j \in r} \bigl(p_j(\bar{y}_j) + \bar{y}_j p_j'(\bar{y}_j)\bigr) < \frac{\pi}{2},
$$

then the linearized delayed equilibrium is locally asymptotically stable. (For equal round-trip delays this was proved by Johari and Tan, and for a single link it reduces to Kelly's $\kappa T (p(\bar{x}) + \bar{x} p'(\bar{x})) < \pi/2$.)

## Proof sketch

For (1), substitute $s = i\omega$ ($\omega > 0$) into $s + \alpha e^{-s\tau} = 0$ to obtain $i\omega = -\alpha(\cos(\omega\tau) - i\sin(\omega\tau))$, which holds iff $\cos(\omega\tau) = 0$ and $\omega = \alpha \sin(\omega\tau)$; the smallest positive crossing occurs at $\omega\tau = \pi/2$ and $\alpha\tau = \pi/2$. For $\alpha\tau \in (0, \pi/2)$, continuity of roots from $\alpha \to 0^+$ (where the dominant root approaches $-\alpha < 0$) keeps all roots in the open left half-plane. For (2), applying the generalized Nyquist stability criterion to the network return-ratio matrix $G(i\omega)$ places every eigenvalue of $G(i\omega)$ strictly inside the convex hull scaled by a factor $c < \pi/2$ of the scalar curve $\frac{e^{-i\theta}}{i\theta}$ ($\theta > 0$); because $\frac{\pi}{2}\frac{e^{-i\theta}}{i\theta}$ first touches $-1$ at $\theta = \pi/2$, keeping every route gain strictly below $\pi/2$ prevents any encirclement of $-1$.

## Depends on

- [Global stability of Kelly's primal congestion control algorithm](kelly-primal-congestion-control-stability.md)

## Proof depends on

- [Global stability of Kelly's primal congestion control algorithm](kelly-primal-congestion-control-stability.md)

## Sources

- L. Massoulié, "Stability of Distributed Congestion Control with Heterogeneous Feedback Delays", *IEEE Transactions on Automatic Control* 47(6):895–902, 2002, [doi:10.1109/TAC.2002.1008356](https://doi.org/10.1109/TAC.2002.1008356), Section III, Theorem 1.
- R. Johari and D. K. H. Tan, "End-to-End Congestion Control for the Internet: Delays and Stability", *IEEE/ACM Transactions on Networking* 9(6):818–832, 2001, [doi:10.1109/90.974534](https://doi.org/10.1109/90.974534), Sections II–IV.
- G. Vinnicombe, "On the Stability of Networks Operating TCP-Like Congestion Control", *IFAC Proceedings Volumes* 35(1):217–222, 2002, [doi:10.3182/20020721-6-ES-1901.00370](https://doi.org/10.3182/20020721-6-ES-1901.00370), Section 1.
- F. P. Kelly, "Mathematical Modelling of the Internet", in *Mathematics Unlimited — 2001 and Beyond*, Springer, 2001, pp. 685–702, [doi:10.1007/978-3-642-56478-9_35](https://doi.org/10.1007/978-3-642-56478-9_35), Section 8.
- R. Srikant, *The Mathematics of Internet Congestion Control*, Birkhäuser, 2004, [doi:10.1007/978-0-8176-8216-3](https://doi.org/10.1007/978-0-8176-8216-3), Chapters 5–6.
