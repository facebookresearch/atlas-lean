# Back equilibrium of continuous-time insider trading

With a risk-neutral insider who knows the asset value and Brownian noise trading, there is an equilibrium in which the price is a function of time and total order flow, and the insider's information is fully incorporated into the price exactly at the horizon.

**Setting.** Trading occurs on $[0,1]$. The liquidation value $\tilde v$ has a continuous, strictly increasing distribution function $F$ on an open interval and $\mathbb{E}[\tilde v^2]<\infty$; it is known to the insider at time $0$. Noise traders' cumulative order is $Z_t=\sigma_zB_t$ with $\sigma_z>0$ and $B$ a Brownian motion independent of $\tilde v$. The insider chooses an admissible order $X$: absolutely continuous, adapted to the insider's information, and integrable enough that the local martingale in the verification argument is a true martingale; market makers observe $Y=X+Z$ and set $P_t=\mathbb{E}[\tilde v\mid\mathcal{F}^Y_t]$. The insider maximizes $\mathbb{E}\big[\int_0^1(\tilde v-P_t)\,\mathrm{d}X_t\big]$.

**Theorem (Back 1992).** Let $h=F^{-1}\circ\Phi(\cdot/\sigma_z)$, so $h(Z_1)$ has law $F$, and

$$
H(t,y)=\mathbb{E}\big[h\big(y+\sigma_z(B_1-B_t)\big)\big],\qquad 0\le t\le1 .
$$

There is an equilibrium with pricing rule $P_t=H(t,Y_t)$ and insider strategy

$$
\mathrm{d}X_t=\frac{h^{-1}(\tilde v)-Y_t}{1-t}\,\mathrm{d}t,\qquad 0\le t<1 .
$$

In it, $Y$ is a Brownian motion with variance $\sigma_z^2$ in its own filtration, $Y_1=h^{-1}(\tilde v)$ almost surely, and $P_1=\tilde v$. For normal $\tilde v$ this reduces to the continuous-time Kyle equilibrium with constant price impact.

## Expansion

- Check that $H$ solves $\partial_tH+\tfrac12\sigma_z^2\partial_{yy}H=0$, so prices are martingales when $Y$ is a Brownian motion.
- Verify optimality: with this pricing rule the insider's value function makes any admissible strategy that drives $Y_1$ to $h^{-1}(\tilde v)$ optimal.
- Show the Brownian bridge strategy achieves this, and that, unconditionally on $\tilde v$, $Y$ is a Brownian motion because $h^{-1}(\tilde v)\sim N(0,\sigma_z^2)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [K. Back, Insider trading in continuous time, Review of Financial Studies 5 (1992), 387-409](https://doi.org/10.1093/rfs/5.3.387)
