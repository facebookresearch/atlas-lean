# Rescaled form of Brunel's mean-field system around a stationary state

Measuring the membrane potential from the stationary mean input in units of the stationary noise, and the rate relative to the stationary rate, turns the mean-field system of Brunel's model A into a fixed Ornstein–Uhlenbeck operator plus a delayed rate term with two dimensionless coupling constants.

**Lemma.** Consider the [mean-field system](brunel-network-mean-field-fokker-planck-system.md) of model A with $\nu_{\mathrm{ext}} > 0$, a [stationary state](brunel-network-stationary-states.md) with rate $\nu_0 > 0$, mean $\mu_0$ and noise $\sigma_0 > 0$, and the stationary recurrent parts $\mu_{0,l} = C_E J \tau (1 - \gamma g) \nu_0$ and $\sigma_{0,l}^2 = C_E J^2 \tau (1 + \gamma g^2) \nu_0$. For a density $P$ and rate $\nu$ define $Q$, $y$ and $n$ by

$$
P = \frac{2 \tau \nu_0}{\sigma_0}\, Q, \qquad y = \frac{V - \mu_0}{\sigma_0}, \qquad \nu(t) = \nu_0 \big(1 + n(t)\big),
$$

and put

$$
G = \frac{C_E J \tau \nu_0 (g\gamma - 1)}{\sigma_0} = -\frac{\mu_{0,l}}{\sigma_0}, \qquad H = \frac{C_E J^2 \tau \nu_0 (1 + g^2 \gamma)}{\sigma_0^2} = \frac{\sigma_{0,l}^2}{\sigma_0^2}, \qquad y_\theta = \frac{\theta - \mu_0}{\sigma_0}, \qquad y_r = \frac{V_r - \mu_0}{\sigma_0}.
$$

Then $0 < H < 1$, $\sigma^2(t) = \sigma_0^2 \big(1 + H n(t - D)\big)$, and $(P, \nu)$ satisfies the Fokker–Planck equation and the threshold and reset conditions of the system (items 1 to 3) if and only if $(Q, n)$ satisfies, on $y < y_r$ and on $y_r < y < y_\theta$,

$$
\tau \frac{\partial Q}{\partial t} = \frac{1}{2} \frac{\partial^2 Q}{\partial y^2} + \frac{\partial}{\partial y}(y Q) + n(t - D) \Big(G \frac{\partial Q}{\partial y} + \frac{H}{2} \frac{\partial^2 Q}{\partial y^2}\Big),
$$

with $Q(y_\theta, t) = 0$, $Q$ continuous at $y_r$, and

$$
\frac{\partial Q}{\partial y}(y_\theta, t) = -\frac{1 + n(t)}{1 + H n(t - D)}, \qquad \frac{\partial Q}{\partial y}(y_r^+, t) - \frac{\partial Q}{\partial y}(y_r^-, t) = -\frac{1 + n(t - \tau_{rp})}{1 + H n(t - D)} .
$$

The stationary state itself is $n = 0$ with $Q = Q_0$, where $Q_0(y) = e^{-y^2} \int_{\max(y, y_r)}^{y_\theta} e^{u^2}\, du$.

## Depends on

- [Delayed mean-field Fokker–Planck system of Brunel's sparse excitatory–inhibitory network](brunel-network-mean-field-fokker-planck-system.md)
- [Stationary states of Brunel's sparse excitatory–inhibitory network](brunel-network-stationary-states.md)

## Proof depends on

- [Delayed mean-field Fokker–Planck system of Brunel's sparse excitatory–inhibitory network](brunel-network-mean-field-fokker-planck-system.md)
- [Stationary states of Brunel's sparse excitatory–inhibitory network](brunel-network-stationary-states.md)

## Remarks

The source's claims beyond the statement above. $G$ is positive when inhibition dominates ($g\gamma > 1$), and $G$ and $H$ measure the strength of the recurrent interactions relative to the total input (Brunel 2000, Sec. 5, after Eq. (30)). The source studies the stability of the stationary state by linearizing this system in $n$ and $Q - Q_0$ (Sec. 5 and Appendix A.3, Eqs. (36)–(39)).

## Sources

- N. Brunel, "Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons", *Journal of Computational Neuroscience* 8(3) (2000), 183–208, Sec. 5, Eqs. (28)–(31), and Appendix A.3, Eq. (36) for $Q_0$, <https://doi.org/10.1023/A:1008925309027>; author's copy: <http://webhome.phy.duke.edu/~nb170/pdfs/brunel00JCNS.pdf>.
