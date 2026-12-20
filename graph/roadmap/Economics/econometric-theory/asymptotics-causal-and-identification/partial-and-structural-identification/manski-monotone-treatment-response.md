# Manski sharp bounds under monotone treatment response

Manski showed that if every unit's response is weakly increasing in an ordered treatment, the realized outcome bounds counterfactual outcomes on one side, giving sharp bounds on mean outcomes and a sharp zero lower bound on the effect of raising treatment.

**Setting.** An ordered treatment set $\mathcal T\subseteq\mathbb{R}$; each unit $j$ has a response function $y_j(\cdot):\mathcal T\to[y_0,y_1]$ with $-\infty<y_0<y_1<\infty$, a realized treatment $z_j$ and realized outcome $y_j=y_j(z_j)$. The data reveal the joint law of $(y,z)$. Monotone treatment response (MTR): $t\ge s$ implies $y_j(t)\ge y_j(s)$ for every $j$.

**Theorem (Manski 1997).** Under MTR, for each $t\in\mathcal T$ the sharp bounds on $\mathbb{E}[y(t)]$ are

$$
\mathbb{E}\big[y\,1\{z\le t\}+y_0\,1\{z>t\}\big]\le\mathbb{E}[y(t)]\le\mathbb{E}\big[y\,1\{z\ge t\}+y_1\,1\{z<t\}\big].
$$

For $s<t$ in $\mathcal T$, the sharp bounds on $\mathbb{E}[y(t)-y(s)]$ have lower endpoint $0$ and upper endpoint equal to the upper bound for $\mathbb{E}[y(t)]$ minus the lower bound for $\mathbb{E}[y(s)]$.

**Proof idea.** For $z_j\le t$, MTR gives $y_j\le y_j(t)\le y_1$; for $z_j\ge t$ it gives $y_0\le y_j(t)\le y_j$. Response functions equal to $y_j$ on one side of $z_j$ and to the range endpoint on the other are monotone and attain each bound, which yields sharpness; the constant response $y_j(\cdot)\equiv y_j$ attains the zero lower bound on the effect.

## Depends on

- [Manski worst-case bounds on treatment effects](manski-worst-case-treatment-bounds.md)
- [Identified set and sharpness](identified-set-and-sharp-bounds.md)

## Proof depends on

None.

## Sources

- [C. F. Manski, Monotone Treatment Response, Econometrica 65 (1997), 1311ff.](https://doi.org/10.2307/2171738)
