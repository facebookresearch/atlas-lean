# Loewenstein–Prelec generalized hyperbolic discounting

If the extra delay needed to compensate a fixed delay grows linearly with the base delay, as the common difference effect suggests, then a separable discount function must be a generalized hyperbola, which tends to exponential discounting as the curvature vanishes.

**Setting.** Preferences over dated gains $(x,t)\in(0,\infty)\times[0,\infty)$ have a separable representation $(x,t)\succsim(y,s)\iff v(x)\varphi(t)\ge v(y)\varphi(s)$, where $v:(0,\infty)\to(0,\infty)$ is continuous, strictly increasing and onto, and $\varphi:[0,\infty)\to(0,\infty)$ is continuous, strictly decreasing, with $\varphi(0)=1$. Delay equivalence with parameter $\alpha>0$: whenever $(x,0)\sim(y,s)$,

$$
(x,t)\sim(y,\,t+s+\alpha st)\quad\text{for all }t\ge0.
$$

**Theorem (Loewenstein and Prelec 1992).** Delay equivalence with parameter $\alpha$ holds if and only if there is $\beta>0$ with

$$
\varphi(t)=(1+\alpha t)^{-\beta/\alpha}\qquad(t\ge0).
$$

As $\alpha\to0$ the hyperbola converges to $e^{-\beta t}$.

**Remark.** From $(x,0)\sim(y,s)$, $v(x)=v(y)\varphi(s)$, and the axiom gives $\varphi(t+s+\alpha st)=\varphi(t)\varphi(s)$. With $z=1+\alpha t$ the map $G(z)=\varphi((z-1)/\alpha)$ satisfies $G(zz')=G(z)G(z')$ on $[1,\infty)$; continuity and strict decrease give $G(z)=z^{-\beta/\alpha}$. Ontoness of $v$ guarantees indifferent pairs for every $s$.

## Depends on

- [Discounted utility over dated outcomes](discounted-utility-time-preference.md)

## Proof depends on

None.

## Sources

- [Loewenstein and Prelec (1992), Anomalies in Intertemporal Choice: Evidence and an Interpretation, Quarterly Journal of Economics 107](https://doi.org/10.2307/2118482)
