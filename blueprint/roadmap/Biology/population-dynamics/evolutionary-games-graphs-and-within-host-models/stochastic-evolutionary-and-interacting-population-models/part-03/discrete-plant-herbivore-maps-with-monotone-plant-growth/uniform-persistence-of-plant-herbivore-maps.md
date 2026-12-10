# Uniform persistence of plant–herbivore maps

This page concerns two discrete-time plant–herbivore maps with monotone, contest-type plant growth. It asks under which conditions on the plant map and the attack parameter both plant and herbivore stay bounded away from zero for every initial state with both populations present.

**Model.** Let $P_t\ge 0$ be edible plant biomass and $H_t\ge 0$ herbivore density in generation $t=0,1,2,\dots$, so that $P_0$ and $H_0$ are the initial plant biomass and herbivore density and $(P_0,H_0)$ is the initial condition. Let $F(P)=Pf(P)$ be the plant growth map with per capita rate $f$, so that $f(0)$ is the per capita rate at zero plant biomass. With attack parameter $a>0$, consider

$$
\text{Model I:}\quad P_{t+1}=F(P_t)e^{-aH_t},\quad H_{t+1}=P_t\big(1-e^{-aH_t}\big);\qquad
\text{Model II:}\quad P_{t+1}=F(P_t)e^{-aH_t},\quad H_{t+1}=F(P_t)\big(1-e^{-aH_t}\big),
$$

where Model I has herbivores attacking before plant growth and Model II after it. Hypothesis on the plant map, where $F'$ is the derivative of $F$:

- **H1:** $F(0)=0$, $F(P)>0$ and $F'(P)>0$ for $P>0$, and $F(P)\to C>0$ as $P\to\infty$ (monotone, contest-type growth).

Under H1, let $0=\bar P^0<\bar P^1<\dots<\bar P^n$ be the non-degenerate fixed points of $F$, that is, the solutions of $P=F(P)$; they alternate in stability and the largest one $\bar P^n$ is stable and attracts the plant dynamics from above. The smallest positive fixed point is $\bar P^1$.

The boundary equilibria are $(0,0)$ and $(\bar P^i,0)$; in both models the Jacobian at $(\bar P^i,0)$ has eigenvalues $F'(\bar P^i)$ and $a\bar P^i$, so $a\bar P^i$ is the herbivore invasion number at the plant state $\bar P^i$.

The open quadrant is the set $\{(P,H):P>0,\ H>0\}$. For a real sequence $(x_t)$, its limit inferior is $\liminf_{t\to\infty}x_t=\lim_{T\to\infty}\inf_{t\ge T}x_t$, and $\min\{P_t,H_t\}$ is the smaller of $P_t$ and $H_t$.

**Theorem.** Assume H1 for Models I and II, and assume in addition **H3:** the smallest positive fixed point satisfies $a\bar P^1>1$ and $f(0)>1$. *(Uniform persistence.)* Then both models are uniformly persistent with respect to the open quadrant: there is $\epsilon>0$ with $\liminf_{t\to\infty}\min\{P_t,H_t\}\ge\epsilon$ for every initial condition with $P_0H_0>0$.

## Expansion

Persistence uses average Lyapunov functions $L$: $L=P$ near the plant-free set $P=0$, where $P_t/P_0\approx f(0)^t$ grows because $f(0)>1$, and $L=H$ near the plant-only fixed points $(\bar P^i,0)$, where $H_t/H_0\approx(a\bar P^i)^t$ grows because H3 gives $a\bar P^i\ge a\bar P^1>1$ for all $i$.

## Sources

- Y. Kang, D. Armbruster, *Noise and seasonal effects on the dynamics of plant-herbivore models with monotonic plant growth functions*, arXiv:1102.2279 (2011). <https://doi.org/10.48550/arXiv.1102.2279> — Theorem 4.5 (uniform persistence), Section 4.3. Published version: International Journal of Biomathematics 04(03) (2011), 255–274, <https://doi.org/10.1142/s1793524511001234>; the locator above refers to the arXiv version.
