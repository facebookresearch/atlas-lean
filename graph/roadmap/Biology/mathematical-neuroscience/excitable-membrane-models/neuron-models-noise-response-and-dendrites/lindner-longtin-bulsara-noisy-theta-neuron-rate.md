# Lindner-Longtin-Bulsara firing rate and CV of a white-noise-driven theta neuron

For the quadratic integrate-and-fire (theta) neuron driven by white noise, the mean interspike interval and its coefficient of variation are explicit integrals; at the saddle-node point the rate scales as $D^{1/3}$ and the CV is independent of the noise intensity.

Let $dv = (v^2 + \beta)\, dt + \sqrt{2D}\, dW_t$ on $\mathbb{R}$ with $\beta \in \mathbb{R}$, $D > 0$, where a spike is recorded when $v$ reaches $+\infty$ and $v$ is reinjected at $-\infty$, and let $T$ be the interspike interval with mean $\langle T \rangle$ and coefficient of variation $C_V = \sqrt{\operatorname{Var} T} / \langle T \rangle$.

**Theorem (Lindner, Longtin and Bulsara, 2003).** Under the hypotheses above, $\langle T \rangle$ and $\langle T^2 \rangle$ are finite for every $\beta \in \mathbb{R}$ and $D > 0$, and are given by explicit nested integrals; for the mean,

$$
\langle T \rangle = \frac{1}{D} \int_{-\infty}^{\infty} dx \int_{-\infty}^{x} dy\, \exp\Big(\frac{y^3 - x^3}{3D} + \frac{\beta (y - x)}{D}\Big) ,
$$

and a similar triple integral gives $\langle T^2 \rangle$. As $D \to 0$ the rate $1/\langle T \rangle$ tends to $\sqrt{\beta}/\pi$ for $\beta > 0$, while at $\beta = 0$ the scaling $v \mapsto D^{1/3} v$ gives $\langle T \rangle \propto D^{-1/3}$ and a coefficient of variation independent of $D$.

## Depends on

None.

## Proof depends on

- [The theta model of type I excitability](../ermentrout-kopell-canonical-theta-model-for-type-i-excitability.md)
- [Itô's formula](../../../../Probability/stochastic-calculus/it-s-formula/ito-formula.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stationary density and mean first-passage time of the QIF diffusion on the real line with reinjection.
2. Second moment of the passage time and the CV formula.
3. Scaling at the saddle-node on invariant circle point and the D^{1/3} law.

## Sources

- [B. Lindner, A. Longtin and A. Bulsara, *Analytic expressions for rate and CV of a type I neuron driven by white Gaussian noise*, Neural Comput. 15 (2003), 1761-1788](https://doi.org/10.1162/08997660360675035)
