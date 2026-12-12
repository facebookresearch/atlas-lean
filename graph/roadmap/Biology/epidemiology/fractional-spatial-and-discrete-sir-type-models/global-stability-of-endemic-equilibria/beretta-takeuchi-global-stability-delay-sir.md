# Beretta–Takeuchi global stability of an SIR model with time delays

For the SIR model with constant births and a distributed delay in the incidence, a Lyapunov functional shows that the disease-free equilibrium is globally asymptotically stable whenever $R_0\le 1$, for every delay distribution, and the endemic equilibrium that exists for $R_0>1$ is locally asymptotically stable for every delay distribution.

Let $b,\mu,\beta>0$, $\lambda\ge 0$, and let $f$ be a probability density on $[0,h]$, $h\in(0,\infty)$. Consider $\dot S=b-\mu S-\beta S\int_0^hf(\tau)I(t-\tau)d\tau$, $\dot I=\beta S\int_0^hf(\tau)I(t-\tau)d\tau-(\mu+\lambda)I$, $\dot R=\lambda I-\mu R$, with nonnegative continuous initial history on $[-h,0]$, and let $R_0=\beta b/(\mu(\mu+\lambda))$, $S^0=b/\mu$.

**Theorem (Beretta and Takeuchi, 1995).** Under the hypotheses above, if $R_0\le 1$ then $(S^0,0,0)$ is globally asymptotically stable, using the Lyapunov functional

$$
V(t)=S(t)-S^0-S^0\ln\frac{S(t)}{S^0}+I(t)+\beta S^0\int_0^hf(\tau)\int_{t-\tau}^{t}I(\theta)\,d\theta\,d\tau ,
$$

and if $R_0>1$ there is a unique endemic equilibrium with $S^*=S^0/R_0$, $I^*=\mu(R_0-1)/\beta$ and $R^*=\lambda I^*/\mu$, which is locally asymptotically stable for every delay density $f$.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Delayed SIR model with births, positivity, boundedness, equilibria and $R_0$.
2. Lyapunov functional for the disease-free equilibrium and LaSalle's invariance principle.
3. Characteristic equation at the endemic equilibrium and its delay-independent stability.

## Sources

- [E. Beretta and Y. Takeuchi, *Global stability of an SIR epidemic model with time delays*, Journal of Mathematical Biology 33 (1995), 250-260](https://doi.org/10.1007/BF00169563)
