# Dissipativity of monotone plant–herbivore maps

This page concerns two discrete-time plant–herbivore maps in which the plant grows by a monotone, contest-type map. It asks how large plant biomass and herbivore density can stay in the long run.

**Model.** Let $P_t\ge 0$ be edible plant biomass and $H_t\ge 0$ herbivore density in generation $t=0,1,2,\dots$, and let $F(P)=Pf(P)$ be the plant growth map with per capita rate $f$. With attack parameter $a>0$, consider

$$
\text{Model I:}\quad P_{t+1}=F(P_t)e^{-aH_t},\quad H_{t+1}=P_t\big(1-e^{-aH_t}\big);\qquad
\text{Model II:}\quad P_{t+1}=F(P_t)e^{-aH_t},\quad H_{t+1}=F(P_t)\big(1-e^{-aH_t}\big),
$$

where Model I has herbivores attacking before plant growth and Model II after it. Hypothesis on the plant map, where $F'$ is the derivative of $F$:

- **H1:** $F(0)=0$, $F(P)>0$ and $F'(P)>0$ for $P>0$, and $F(P)\to C>0$ as $P\to\infty$ (monotone, contest-type growth).

Under H1, let $0=\bar P^0<\bar P^1<\dots<\bar P^n$ be the non-degenerate fixed points of $F$, that is, the solutions of $P=F(P)$; they alternate in stability and the largest one $\bar P^n$ is stable and attracts the plant dynamics from above.

For a real sequence $(x_t)$, its limit superior is $\limsup_{t\to\infty}x_t=\lim_{T\to\infty}\sup_{t\ge T}x_t$, and $\max\{P_t,H_t\}$ is the larger of $P_t$ and $H_t$.

**Lemma.** Assume H1 for Models I and II. *(Dissipativity.)* $\limsup_{t\to\infty}\max\{P_t,H_t\}\le\bar P^n$.

## Sources

- Y. Kang, D. Armbruster, *Noise and seasonal effects on the dynamics of plant-herbivore models with monotonic plant growth functions*, arXiv:1102.2279 (2011). <https://doi.org/10.48550/arXiv.1102.2279> — Lemma 4.1 (dissipativity), Section 4. Published version: International Journal of Biomathematics 04(03) (2011), 255–274, <https://doi.org/10.1142/s1793524511001234>; the locator above refers to the arXiv version.
