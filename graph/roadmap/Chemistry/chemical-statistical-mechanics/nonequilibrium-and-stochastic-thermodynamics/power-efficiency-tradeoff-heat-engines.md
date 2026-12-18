# Shiraishi-Saito-Tasaki Power-Efficiency Trade-Off

For a steady-state heat engine described by a Markov jump process, the squared heat current from the hot bath is bounded by a kinetic coefficient times the entropy production rate, so the power output is at most a constant times $\eta(\eta_{C}-\eta)$ and finite power is incompatible with Carnot efficiency.

Let $X$ be finite and let transitions be mediated by two baths $\nu\in\{h,c\}$ at inverse temperatures $0<\beta_{h}<\beta_{c}$, with Carnot efficiency $\eta_{C}=1-\beta_{h}/\beta_{c}$. For each $\nu$ let $w^{\nu}(y\to x)\ge0$, $x\ne y$, be rates with $w^{\nu}(y\to x)>0$ iff $w^{\nu}(x\to y)>0$, and let $q^{\nu}(y\to x)=-q^{\nu}(x\to y)$ be the heat absorbed from bath $\nu$ in that transition, with local detailed balance $w^{\nu}(y\to x)/w^{\nu}(x\to y)=e^{-\beta_{\nu}q^{\nu}(y\to x)}$. Assume the total chain is irreducible with stationary distribution $p>0$. Define the steady heat currents, entropy production rate and kinetic coefficient

$$
J_{\nu}=\sum_{x\ne y}w^{\nu}(y\to x)p_{y}\,q^{\nu}(y\to x),\qquad \sigma=-\beta_{h}J_{h}-\beta_{c}J_{c},\qquad \Theta_{h}=\frac12\sum_{x\ne y}w^{h}(y\to x)p_{y}\,q^{h}(y\to x)^{2},
$$

and the power $P=J_{h}+J_{c}$ (energy balance in the steady state). Then $\sigma\ge0$ and

$$
J_{h}^{2}\le\Theta_{h}\,\sigma .
$$

Consequently, if $J_{h}>0$ and $P\ge 0$, then with $\eta=P/J_{h}\in[0,\eta_{C}]$,

$$
P\le\Theta_{h}\,\beta_{c}\,\eta\,(\eta_{C}-\eta).
$$

In particular $P>0$ forces $\eta<\eta_{C}$, and $\eta\to\eta_{C}$ with $\Theta_{h}$ bounded forces $P\to0$.

## Context

The trade-off rules out heat engines that run at Carnot efficiency with finite power, a question central to the thermodynamics of molecular motors, thermoelectric and chemical engines.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the steady state, $\sigma$ equals the nonnegative sum $\frac12\sum_{\nu}\sum_{x\ne y}(a^{\nu}_{xy}-a^{\nu}_{yx})\ln(a^{\nu}_{xy}/a^{\nu}_{yx})$ with $a^{\nu}_{xy}=w^{\nu}(y\to x)p_{y}$, by local detailed balance and stationarity. Writing $J_{h}=\frac12\sum_{x\ne y}(a^{h}_{xy}-a^{h}_{yx})q^{h}(y\to x)$, the Cauchy-Schwarz inequality and $(a-b)^{2}/(a+b)\le\frac12(a-b)\ln(a/b)$ give $J_{h}^{2}\le\Theta_{h}\sigma_{h}\le\Theta_{h}\sigma$, where $\sigma_{h}$ is the hot-bath part of the entropy production. Substituting $J_{c}=P-J_{h}$ gives $\sigma=\beta_{c}J_{h}(\eta_{C}-\eta)$, dividing $J_{h}^{2}\le\Theta_{h}\beta_{c}J_{h}(\eta_{C}-\eta)$ by $J_{h}>0$ gives $J_{h}\le\Theta_{h}\beta_{c}(\eta_{C}-\eta)$, and multiplying by $\eta\ge 0$ yields the power bound. Key sub-lemmas: the bath-resolved steady-state entropy production identity, the logarithmic-mean inequality and the steady-state energy balance.

## Sources

- [N. Shiraishi, K. Saito and H. Tasaki, Universal trade-off relation between power and efficiency for heat engines, Phys. Rev. Lett. 117 (2016) 190601](https://doi.org/10.1103/PhysRevLett.117.190601)
