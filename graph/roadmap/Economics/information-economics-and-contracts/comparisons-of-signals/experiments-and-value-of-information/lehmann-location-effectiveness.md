# Lehmann effectiveness ordering of experiments

For experiments with monotone likelihood ratios, a quantile-based comparison weaker than Blackwell sufficiency already guarantees higher value in every monotone decision problem.

**Setting.** States $\theta\in\Theta\subseteq\mathbb R$; experiments $X$ and $Y$ with continuous CDFs $F_\theta$ and $G_\theta$, each with the monotone likelihood ratio property. $X$ is more effective than $Y$ if for every $y$

$$
\theta\mapsto F_\theta^{-1}\big(G_\theta(y)\big)\ \text{ is nondecreasing.}
$$

**Theorem (Lehmann 1988).** If $X$ is more effective than $Y$, then for every monotone decision problem $(u,p)$,

$$
V(X;u,p)\ge V(Y;u,p).
$$

Blackwell sufficiency of $X$ for $Y$ implies effectiveness but not conversely; for regular location families $F_\theta(x)=F(x-\theta)$, $G_\theta(y)=G(y-\theta)$ with $\Theta=\mathbb R$ and continuous strictly increasing base CDFs, effectiveness holds iff $F^{-1}\circ G-\mathrm{id}$ is nonincreasing, that is $G$ is more dispersed than $F$. For a restricted state set, dispersion remains sufficient but the converse need not hold.

## Expansion

- Under MLRP, optimal rules in monotone problems can be taken monotone in the observation.
- Given a monotone rule $a(y)$, define $\hat a(x)=a(h_\theta^{-1}(x))$ along the quantile map and show it does at least as well state by state in the relevant sense.
- For location families, compute the quantile map explicitly to obtain the dispersion criterion.

## Depends on

- [Monotone decision problem](monotone-decision-problem.md)

## Proof depends on

- [Monotone decision problem](monotone-decision-problem.md)

## Sources

- [Lehmann, E. L. (1988). Comparing Location Experiments. The Annals of Statistics 16, 521–533](https://doi.org/10.1214/aos/1176350818)
