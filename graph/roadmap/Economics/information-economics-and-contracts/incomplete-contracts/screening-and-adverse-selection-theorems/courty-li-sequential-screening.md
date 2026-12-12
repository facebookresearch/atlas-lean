# Courty–Li sequential screening

When buyers learn their valuations gradually, a seller screens them by a menu of refund contracts chosen before the valuation is known; distortions follow a dynamic virtual valuation and go down or up depending on whether types are ordered by stochastic dominance or by risk.

**Setting.** At date $1$ the buyer privately learns $\theta\in[\underline\theta,\overline\theta]$, with distribution $F$ and continuous density $f>0$. At date $2$ the buyer privately learns a valuation $v\in[\underline v,\overline v]$ for one unit, drawn from $G(\cdot\mid\theta)$ with density $g(v\mid\theta)>0$ and $G$ differentiable in $\theta$. The seller's unit cost is $c\in(\underline v,\overline v)$. A refund contract is a pair $(a,k)$: an advance payment $a$ at date $1$ and an option to buy at exercise price $k$ at date $2$. Define

$$
\phi(v,\theta)=v+\frac{1-F(\theta)}{f(\theta)}\,\frac{G_\theta(v\mid\theta)}{g(v\mid\theta)}.
$$

Assume $\phi(\cdot,\theta)$ is strictly increasing, let $k(\theta)$ solve $\phi(k(\theta),\theta)=c$ (truncated to $[\underline v,\overline v]$), and assume the cutoff rule is implementable at date $1$.

**Theorem (Courty and Li 2000).** The optimal sequential mechanism is implemented by the menu of refund contracts $\{(a(\theta),k(\theta))\}$, the buyer obtaining the unit iff $v\ge k(\theta)$, and $k(\overline\theta)=c$. (i) If types are ordered by first-order stochastic dominance, $G_\theta\le0$, then $k(\theta)\ge c$: under-provision. (ii) If types are ordered by mean-preserving spreads with $G_\theta(v\mid\theta)\ge0$ for $v\le\hat v$ and $\le0$ for $v\ge\hat v$, then $k(\theta)\le c$ when $c<\hat v$ (over-provision) and $k(\theta)\ge c$ when $c>\hat v$.

## Expansion

- Apply the revelation principle across both dates and write date-$2$ incentive compatibility as a cutoff rule.
- Use the date-$1$ envelope condition with the integration-by-parts term $G_\theta/g$ to obtain the dynamic virtual valuation $\phi$.
- Maximize pointwise, sign the distortion from the sign of $G_\theta$, and recover the advance payments.

## Depends on

- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)

## Proof depends on

- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)
- [Mussa–Rosen quality screening: no distortion at the top](mussa-rosen-no-distortion-at-top.md)

## Sources

- [Courty and Li (2000), Sequential Screening, Review of Economic Studies 67, 697–717](https://doi.org/10.1111/1467-937x.00150)
