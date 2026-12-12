# Wang–Wu traveling waves of a diffusive Kermack–McKendrick model with nonlocal delayed transmission

For the diffusive Kermack–McKendrick model in which infection acts after a latent delay through a spatially nonlocal kernel, travelling waves exist if and only if $R_0>1$ and the speed is at least a minimal speed $c^*$ defined by a delay-dependent characteristic equation.

Let $d,\beta,\gamma,S_0,\tau>0$ and let $f$ be a nonnegative symmetric probability kernel on $\mathbb{R}$ with exponential moments. Consider $S_t=dS_{xx}-\beta S\,(f*I)(x,t-\tau)$, $I_t=dI_{xx}+\beta S\,(f*I)(x,t-\tau)-\gamma I$, with $R_0=\beta S_0/\gamma$, and for $\lambda>0$, $c>0$ let

**Theorem (Wang and Wu, 2010).** Under the hypotheses above, with the characteristic function

$$
\Delta(\lambda,c)=d\lambda^2-c\lambda-\gamma+\beta S_0\,e^{-\lambda c\tau}\int_{\mathbb{R}}f(y)\,e^{-\lambda y}\,dy ,
$$

and $c^*=\inf\{c>0:\ \Delta(\lambda,c)=0\text{ for some }\lambda>0\}$, travelling waves connecting $(S_0,0)$ to $(S_\infty,0)$ with $S_\infty<S_0$ exist for every $c\ge c^*$ when $R_0>1$, and do not exist for $c<c^*$ or when $R_0\le 1$; moreover $c^*$ is nonincreasing in the latent delay $\tau$.

## Depends on

None.

## Proof depends on

- [Schauder Fixed Point](../../../../Analysis/not-yet-classified/schauder-fixed-point.md)
- [Asymptotic speed of propagation for the spatial Kermack–McKendrick epidemic](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/asymptotic-speed-of-propagation-for-the-spatial-kendall-type-epidemic.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nonlocal delayed diffusive SIR model and the characteristic function $\Delta$.
2. Construction of upper and lower solutions and Schauder's fixed point theorem on bounded intervals.
3. Limiting argument, nonexistence below $c^*$ and monotonicity of $c^*$ in the delay.

## Sources

- [Z.-C. Wang and J. Wu, *Travelling waves of a diffusive Kermack–McKendrick epidemic model with non-local delayed transmission*, Proceedings of the Royal Society A 466 (2010), 237-261](https://doi.org/10.1098/rspa.2009.0377)
