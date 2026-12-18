# McCluskey's complete global stability for the SIR model with distributed or discrete delay

For the SIR model with constant recruitment and an infection delay that is discrete or arbitrarily distributed, a Volterra-type Lyapunov functional shows that the endemic equilibrium is globally asymptotically stable whenever $R_0>1$, with no extra condition on the delay.

Let $\Lambda,\mu,\beta>0$, $\gamma\ge 0$, and let $f$ be a probability density on $[0,h]$, $h\in(0,\infty)$ (or a Dirac mass at $h$ for a discrete delay). Consider $\dot S=\Lambda-\mu S-\beta S(t)\int_0^hf(\tau)I(t-\tau)\,d\tau$ and $\dot I=\beta S(t)\int_0^hf(\tau)I(t-\tau)\,d\tau-(\mu+\gamma)I$, with nonnegative continuous initial data on $[-h,0]$ and $I(0)>0$ (so $I(t)>0$ for all $t\ge 0$), and let $R_0=\beta\Lambda/(\mu(\mu+\gamma))$, with endemic equilibrium $(S^*,I^*)$ when $R_0>1$. Write $g(x)=x-1-\ln x$.

**Theorem (McCluskey, 2010).** Under the hypotheses above, if $R_0>1$ then $(S^*,I^*)$ is globally asymptotically stable, using the Lyapunov functional

$$
V(t)=S^*g\Bigl(\frac{S(t)}{S^*}\Bigr)+I^*g\Bigl(\frac{I(t)}{I^*}\Bigr)+\beta S^*I^*\int_0^hf(\tau)\int_{t-\tau}^{t}g\Bigl(\frac{I(\theta)}{I^*}\Bigr)d\theta\,d\tau ,
$$

whose derivative along solutions is nonpositive, and the largest invariant set on which it vanishes is the equilibrium, so LaSalle's invariance principle gives global attractivity; if $R_0\le 1$ the disease-free equilibrium $(\Lambda/\mu,0)$ is globally asymptotically stable.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Korobeinikov–Maini theorem, endemic case, SIR](../../sir-seir-and-sis-models/global-stability-with-nonlinear-incidence/sir-endemic-globally-stable.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Delay SIR model, positivity and boundedness of solutions, equilibria and $R_0$.
2. Lyapunov functional with the integral term and computation of its derivative using $g\ge 0$.
3. LaSalle invariance principle for functional differential equations and global stability.

## Sources

- [C. C. McCluskey, *Complete global stability for an SIR epidemic model with delay — Distributed or discrete*, Nonlinear Analysis: Real World Applications 11 (2010), 55-59](https://doi.org/10.1016/j.nonrwa.2008.10.014)
