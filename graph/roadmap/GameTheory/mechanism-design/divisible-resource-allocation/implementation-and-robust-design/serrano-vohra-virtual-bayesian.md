# Characterization of virtual Bayesian implementation

Serrano and Vohra characterized virtual Bayesian implementation: under a mild no-total-indifference condition, a social choice function is virtually implementable in pure Bayesian equilibrium exactly when it is incentive compatible and virtually monotonic, a condition much weaker than Bayesian monotonicity.

**Setting.** Use the notation of [Bayesian monotonicity](bayesian-monotonicity.md) with $n\ge 2$ agents, finite type sets, support $T$, a common prior $q$ with positive marginals, outcomes $A$, and lottery-valued SCFs $x:T\to\Delta(A)$ evaluated by expected utility; virtual implementation in pure-strategy Bayesian equilibrium is as in [virtual implementation](virtual-implementation.md), with distance $\sup_{t\in T}\max_a\lvert x(t)(a)-x'(t)(a)\rvert$.

- **No total indifference.** For every agent $j$, type $t_j$ and nonempty $S\subseteq T_{-j}$ with $\{t_j\}\times S\subseteq T$ there are $a,a'\in A$ with $\sum_{t_{-j}\in S}q(t_{-j}\mid t_j)u_j(a,t)\ne\sum_{t_{-j}\in S}q(t_{-j}\mid t_j)u_j(a',t)$.
- **Incentive compatibility.** $U_i(f\mid t_i)\ge U_i(f_{\tau_i}\mid t_i)$ for all $i$ and $t_i,\tau_i\in T_i$.
- **Virtual monotonicity.** For every deception $\alpha$ with $f\circ\alpha\ne f$ on $T$ there exist an agent $i$, a type $t_i$, an incentive-compatible SCF $x$ and an SCF $y$ with

$$
U_i(y\circ\alpha\mid t_i)>U_i(x\circ\alpha\mid t_i)\quad\text{and}\quad U_i(x\mid t_i')\ge U_i(y_{\alpha_i(t_i)}\mid t_i')\ \text{ for all }t_i'\in T_i .
$$

**Theorem (Serrano and Vohra 2005).** In an environment satisfying no total indifference, a social choice function $f$ is virtually Bayesian implementable if and only if it satisfies incentive compatibility and virtual monotonicity.

**Remark.** Taking $x=f$ recovers Bayesian monotonicity of $f$, so for incentive-compatible rules virtual monotonicity is weaker; the preference reversal need only hold for some incentive-compatible rule, which can be taken arbitrarily close to $f$.

## Depends on

- [Virtual implementation](virtual-implementation.md)
- [Bayesian monotonicity](bayesian-monotonicity.md)

## Proof depends on

None.

## Expansion

- Necessity: rules $f_\varepsilon$ exactly implementable and close to $f$ are incentive compatible and Bayesian monotonic; for small $\varepsilon$ a deception that changes $f$ also changes $f_\varepsilon$, and the reversal for $f_\varepsilon$ gives $x=f_\varepsilon$.
- Sufficiency: a canonical mechanism in which, with high probability, $f$ is applied to reported types, and with small probability test lotteries built from the pairs $(x,y)$ attached to each test agent and deception are triggered.
- No total indifference supplies lotteries that break every deception not handled by the test pairs, and incentive compatibility keeps truth-telling an equilibrium; all equilibria then yield rules within $\varepsilon$ of $f$.

## Sources

- [Serrano and Vohra, A characterization of virtual Bayesian implementation, Games and Economic Behavior 50 (2005), 312-331](https://doi.org/10.1016/j.geb.2004.02.003)
