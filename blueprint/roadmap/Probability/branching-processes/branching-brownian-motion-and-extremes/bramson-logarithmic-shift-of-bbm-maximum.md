# Bramson's logarithmic shift for the maximum of branching Brownian motion

The maximum $M_t$ of standard one-dimensional binary branching Brownian motion lags behind the linear front $\sqrt{2}\,t$ by the exact logarithmic correction $-\frac{3}{2\sqrt{2}}\ln t$, converging in law to the critical FKPP traveling wave.

Let $M_t = \max_{u \in \mathcal{N}(t)} X_u(t)$ be the maximum of standard 1D binary branching Brownian motion started from a single particle at $0$, and define Bramson's centering function

$$
m(t) = \sqrt{2}\,t - \frac{3}{2\sqrt{2}} \ln t \qquad (t \ge 1).
$$

Then there exists a constant $C_0 \in \mathbb{R}$ such that for every $x \in \mathbb{R}$,

$$
\lim_{t \to \infty} \mathbb{P}\bigl(M_t - m(t) \ge x\bigr) = w_{\sqrt{2}}(x + C_0),
$$

where $w_{\sqrt{2}}$ is the critical traveling-wave solution of the FKPP equation $\partial_t u = \frac{1}{2}\partial_x^2 u + u(1 - u)$ at minimal speed $c^* = \sqrt{2}$.

By comparison, the maximum of $\lfloor e^t \rfloor$ independent standard Brownian motions at time $t$ concentrates around $\sqrt{2}\,t - \frac{1}{2\sqrt{2}}\ln t$; the factor-of-$3$ difference in the logarithmic coefficient ($-\frac{3}{2\sqrt{2}}$ versus $-\frac{1}{2\sqrt{2}}$) reflects the barrier constraint keeping extremal ancestral trajectories below the linear envelope $\sqrt{2}\,s$.

## Depends on

- [McKean's FKPP representation for the maximum of branching Brownian motion](mckean-fkpp-representation-of-bbm-maximum.md)
- [Minimal traveling-wave speed and critical front of the FKPP equation](fkpp-minimal-traveling-wave-speed-and-critical-front.md)

## Proof depends on

- [McKean's FKPP representation for the maximum of branching Brownian motion](mckean-fkpp-representation-of-bbm-maximum.md)
- [Minimal traveling-wave speed and critical front of the FKPP equation](fkpp-minimal-traveling-wave-speed-and-critical-front.md)
- [Brownian bridge from x to y](../../stochastic-calculus/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-bridge.md)

## Sources

- M. Bramson, *Maximal displacement of branching Brownian motion*, Comm. Pure Appl. Math. 31(5) (1978), 531–581, Theorem 1, [Wiley](https://doi.org/10.1002/cpa.3160310502).
- M. Bramson, *Convergence of solutions of the Kolmogorov equation to travelling waves*, Mem. Amer. Math. Soc. 44(285) (1983), Theorem A, [AMS](https://doi.org/10.1090/memo/0285).
- A. Bovier, *Gaussian Processes on Trees*, Cambridge University Press (2017), [Cambridge University Press](https://doi.org/10.1017/9781316675779).
