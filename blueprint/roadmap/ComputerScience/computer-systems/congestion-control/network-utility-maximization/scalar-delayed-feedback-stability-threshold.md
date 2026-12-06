# Stability threshold of the scalar delayed feedback equation

The delayed feedback equation $\dot{y}(t) = -\alpha\, y(t - \tau)$ is asymptotically stable exactly when its gain–delay product is below $\pi/2$.

**Theorem.** Let $\alpha, \tau > 0$. Every root $s \in \mathbb{C}$ of the characteristic quasipolynomial $s + \alpha e^{-s\tau} = 0$ ($\alpha, \tau > 0$) has strictly negative real part ($\mathrm{Re}(s) < 0$) if and only if

$$
\alpha \tau < \frac{\pi}{2},
$$

with a Hopf bifurcation (purely imaginary eigenvalues $s = \pm i \pi / (2\tau)$) at $\alpha \tau = \pi / 2$.

## Proof sketch

Substitute $s = i\omega$ ($\omega > 0$) into $s + \alpha e^{-s\tau} = 0$ to obtain $i\omega = -\alpha(\cos(\omega\tau) - i\sin(\omega\tau))$, which holds iff $\cos(\omega\tau) = 0$ and $\omega = \alpha \sin(\omega\tau)$; the smallest positive crossing occurs at $\omega\tau = \pi/2$ and $\alpha\tau = \pi/2$. For $\alpha\tau \in (0, \pi/2)$, continuity of roots from $\alpha \to 0^+$ (where the dominant root approaches $-\alpha < 0$) keeps all roots in the open left half-plane.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Massoulié, "Stability of Distributed Congestion Control with Heterogeneous Feedback Delays", *IEEE Transactions on Automatic Control* 47(6):895–902, 2002, [doi:10.1109/TAC.2002.1008356](https://doi.org/10.1109/TAC.2002.1008356), Section III, Theorem 1.
- R. Johari and D. K. H. Tan, "End-to-End Congestion Control for the Internet: Delays and Stability", *IEEE/ACM Transactions on Networking* 9(6):818–832, 2001, [doi:10.1109/90.974534](https://doi.org/10.1109/90.974534), Sections II–IV.
- G. Vinnicombe, "On the Stability of Networks Operating TCP-Like Congestion Control", *IFAC Proceedings Volumes* 35(1):217–222, 2002, [doi:10.3182/20020721-6-ES-1901.00370](https://doi.org/10.3182/20020721-6-ES-1901.00370), Section 1.
- F. P. Kelly, "Mathematical Modelling of the Internet", in *Mathematics Unlimited — 2001 and Beyond*, Springer, 2001, pp. 685–702, [doi:10.1007/978-3-642-56478-9_35](https://doi.org/10.1007/978-3-642-56478-9_35), Section 8.
- R. Srikant, *The Mathematics of Internet Congestion Control*, Birkhäuser, 2004, [doi:10.1007/978-0-8176-8216-3](https://doi.org/10.1007/978-0-8176-8216-3), Chapters 5–6.
