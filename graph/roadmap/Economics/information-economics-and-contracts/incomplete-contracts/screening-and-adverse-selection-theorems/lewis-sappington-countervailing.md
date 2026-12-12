# Lewis–Sappington countervailing incentives

When an agent's outside option falls with its cost, the agent may want to overstate or understate its cost, so the binding participation constraint moves to an interior interval of types, output is distorted downward for low-cost types and upward for high-cost types, and intermediate types are pooled.

**Setting.** The agent's marginal cost $\theta\in[\underline\theta,\overline\theta]$ is private, with distribution $F$, continuous density $f>0$, and both $\theta+\frac{F(\theta)}{f(\theta)}$ and $\theta-\frac{1-F(\theta)}{f(\theta)}$ strictly increasing. Producing $q\ge0$ for transfer $t$ gives the agent $t-\theta q$ and the principal $V(q)-t$, with $V$ strictly concave, $V'>0$ and $V'(q)\to0$; first-best output $q^{FB}(\theta)$ solves $V'(q)=\theta$. The reservation utility is type dependent, $U_0(\theta)=\bar u-k\theta$ with $k>0$, and $k=q^{FB}(\theta^*)$ for some $\theta^*\in(\underline\theta,\overline\theta)$.

**Theorem (Lewis and Sappington 1989).** Let $\theta_1<\theta^*<\theta_2$ solve $\theta_1+\frac{F(\theta_1)}{f(\theta_1)}=\theta^*$ and $\theta_2-\frac{1-F(\theta_2)}{f(\theta_2)}=\theta^*$. The optimal output is

$$
V'(q^*(\theta))=\begin{cases}\theta+\frac{F(\theta)}{f(\theta)}, & \theta<\theta_1,\\ \theta^*, & \theta_1\le\theta\le\theta_2,\\ \theta-\frac{1-F(\theta)}{f(\theta)}, & \theta>\theta_2,\end{cases}
$$

so $q^*<q^{FB}$ on $(\underline\theta,\theta_1)$, $q^*=k$ on $[\theta_1,\theta_2]$, $q^*>q^{FB}$ on $(\theta_2,\overline\theta)$, and $q^*=q^{FB}$ at both endpoints. Participation binds exactly on $[\theta_1,\theta_2]$.

## Expansion

- Use the envelope condition $U'(\theta)=-q(\theta)$ and convexity of $U$; participation $U\ge U_0$ binds where $q=k$.
- Below $\theta_1$ rents accrue upward as in standard screening, giving the cost-plus-hazard virtual cost; above $\theta_2$ rents accrue downward, giving the reversed virtual cost.
- Verify monotonicity and continuity of $q^*$ at $\theta_1,\theta_2$.

## Depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)
- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)

## Proof depends on

- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)

## Sources

- [Lewis and Sappington (1989), Countervailing incentives in agency problems, Journal of Economic Theory 49, 294–313](https://doi.org/10.1016/0022-0531(89)90083-5)
