# Jackson characterization of Bayesian implementation

Jackson characterized Bayesian implementation in economic environments: with at least three agents, a social choice set is the set of equilibrium outcomes of some mechanism exactly when it is closed under common-knowledge concatenation, incentive compatible and Bayesian monotonic.

**Setting.** Use the notation of [Bayesian monotonicity](bayesian-monotonicity.md): $n$ agents with finite type sets, support $T$, common prior $q$ with positive marginals, outcome set $A$, utilities $u_i(a,t)$, interim utilities $U_i(x\mid t_i)$, deceptions $\alpha$ and $y_{\tau_i}(t)=y(\tau_i,t_{-i})$. A mechanism $(M,g)$ has message sets $M_i$ and $g:M\to A$; a Bayesian equilibrium is a profile $\sigma_i:T_i\to M_i$ of mutual interim best responses, inducing the SCF $g\circ\sigma$. The social choice set $F$ is Bayesian implementable if (a) for every $x\in F$ some Bayesian equilibrium $\sigma$ has $g\circ\sigma=x$ on $T$, and (b) every Bayesian equilibrium $\sigma$ has $g\circ\sigma\in F$.

- **Incentive compatibility.** Every $x\in F$ satisfies $U_i(x\mid t_i)\ge U_i(x_{\tau_i}\mid t_i)$ for all $i$ and $t_i,\tau_i\in T_i$.
- **Closure.** A pair $(T^1,T^2)$ is a common-knowledge partition if $T^k=T\cap\prod_i T_i^k$ where $\{T_i^1,T_i^2\}$ partitions $T_i$ for each $i$ and $T=T^1\cup T^2$. $F$ is closed if for $x,y\in F$ and any such partition the SCF equal to $x$ on $T^1$ and to $y$ on $T^2$ lies in $F$.
- **Economic environment.** For every SCF $x$ and every $t\in T$ there are agents $i\ne j$ and SCFs $y,z$ with $U_i(y\mid t_i)>U_i(x\mid t_i)$ and $U_j(z\mid t_j)>U_j(x\mid t_j)$.

**Theorem (Jackson 1991).** In an economic environment with $n\ge 3$ agents, a social choice set $F$ is Bayesian implementable if and only if it satisfies closure, incentive compatibility and Bayesian monotonicity.

## Depends on

- [Bayesian monotonicity](bayesian-monotonicity.md)

## Proof depends on

None.

## Expansion

- Necessity: incentive compatibility follows from the revelation principle; closure follows by splicing equilibria across a common-knowledge partition; Bayesian monotonicity follows because if $x\circ\alpha\notin F$ the equilibrium supporting $x$, composed with $\alpha$, is not an equilibrium, and a profitable deviation produces the test rule $y$.
- Sufficiency: an augmented direct mechanism where each agent reports a type, an SCF in $F$, a test SCF and an integer; consistent reports yield the reported rule, a single dissenter can obtain test rules that truthful types do not prefer, and other profiles trigger an integer game.
- The economic-environment hypothesis rules out equilibria of the integer game, since at every profile two agents want to deviate; Bayesian monotonicity rules out equilibria that implement $x\circ\alpha\notin F$, and closure handles reports that coincide only on common-knowledge events.

## Sources

- [Jackson, Bayesian Implementation, Econometrica 59 (1991)](https://doi.org/10.2307/2938265)
