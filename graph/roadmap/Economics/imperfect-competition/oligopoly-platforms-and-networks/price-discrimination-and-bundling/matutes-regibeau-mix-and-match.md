# Matutes-Regibeau compatibility raises prices

In a duopoly selling two-component systems, making components compatible lets consumers mix and match, which splits competition into two separate component markets and softens it: compatible prices and profits are double those under incompatibility.

**Setting.** Consumers are uniform on $[0,1]^2$, a consumer $(x,y)$ having ideal components $x$ and $y$. Firm $A$ offers components $X_A,Y_A$ located at $0$ in each dimension and firm $B$ offers $X_B,Y_B$ located at $1$; marginal costs are zero. Each consumer buys exactly one $X$ and one $Y$, paying linear mismatch cost $t>0$ per unit distance in each dimension. Under *compatibility* any $X$ works with any $Y$; under *incompatibility* consumers must buy a full system from one firm.

**Theorem (Matutes and Regibeau 1988).** Under compatibility the equilibrium component prices are $t$, so a system costs $2t$, and each firm earns $t$. Under incompatibility the symmetric equilibrium system price is $t$ and each firm earns $t/2$. Hence both firms strictly prefer compatibility.

**Proof.** With compatibility, utility is separable, so each component market is a Hotelling market with firms at $0$ and $1$; each has price $t$ and per-firm profit $t/2$, for a total of $t$. With incompatibility, a consumer buys system $A$ at price $P_A$ iff $P_A+t(x+y)\le P_B+t(2-x-y)$, so $A$'s demand is $G\big(1+(P_B-P_A)/(2t)\big)$, where $G$ is the distribution function of $x+y$, with triangular density equal to $1$ at $1$. The density is log-concave, so the first-order condition characterizes the symmetric equilibrium: $\frac12-P\cdot\frac{1}{2t}=0$, giving $P=t$ and profit $t/2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Matutes and Regibeau (1988), Mix and Match: Product Compatibility without Network Externalities, RAND Journal of Economics 19](https://doi.org/10.2307/2555701)
