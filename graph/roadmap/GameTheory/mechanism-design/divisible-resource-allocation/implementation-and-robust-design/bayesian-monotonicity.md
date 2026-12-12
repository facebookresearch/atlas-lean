# Bayesian monotonicity

Bayesian monotonicity is the incomplete-information analogue of Maskin monotonicity: whenever a collective misreport would move the chosen rule outside a social choice set, some type of some agent must display an interim preference reversal that a mechanism can use to destroy the misreporting equilibrium.

**Setting.** There are $n\ge 2$ agents. Agent $i$ has a finite type set $T_i$; let $T\subseteq T_1\times\dots\times T_n$ be the set of type profiles with positive probability under a common prior $q$, so $q(t)>0$ for $t\in T$, and assume every type has positive marginal probability $q_i(t_i)>0$. Beliefs are $q(t_{-i}\mid t_i)=q(t_i,t_{-i})/q_i(t_i)$. Outcomes form a set $A$ and agent $i$ has utility $u_i(a,t)$. A social choice function (SCF) specifies an outcome on the entire report space $\widehat T=\prod_j T_j$, including zero-probability reports. A social choice set $F$ is a nonempty set of target rules on the positive-probability support $T$; write $x\in F$ and $x\circ\alpha\in F$ for membership of the corresponding restrictions to $T$. An implementing rule must specify its off-support extension when checking deviations: every rule in $F$ is taken with one chosen extension to $\widehat T$, the same one in all conditions on $F$, and the conditions are not required for its other extensions. The interim utility of type $t_i$ from $x$ is

$$
U_i(x\mid t_i)=\sum_{t_{-i}:(t_i,t_{-i})\in T}q(t_{-i}\mid t_i)\,u_i\bigl(x(t_i,t_{-i}),(t_i,t_{-i})\bigr).
$$

A deception is a profile $\alpha=(\alpha_1,\dots,\alpha_n)$ of maps $\alpha_i:T_i\to T_i$, not all equal to the identity, with $(x\circ\alpha)(t)=x(\alpha_1(t_1),\dots,\alpha_n(t_n))$. For an SCF $y$ and $\tau_i\in T_i$ put $y_{\tau_i}(t)=y(\tau_i,t_{-i})$. All SCFs are assumed to stay defined on the profiles where they are evaluated.

**Definition (Bayesian monotonicity).** The social choice set $F$ is Bayesian monotonic if for every $x\in F$, with its chosen extension, and every deception $\alpha$ with $x\circ\alpha\notin F$ there exist an agent $i$, a type $t_i\in T_i$ and an SCF $y$ such that

$$
U_i(y\circ\alpha\mid t_i)>U_i(x\circ\alpha\mid t_i)\quad\text{and}\quad U_i(x\mid t_i')\ge U_i(y_{\alpha_i(t_i)}\mid t_i')\ \text{ for all }t_i'\in T_i .
$$

**Interpretation.** The second inequality says that offering type $t_i'$ the rule $y$ indexed by the announced type $\alpha_i(t_i)$ never tempts a truthful agent away from $x$; the first says that under the deception the type $t_i$ strictly gains from that offer, so the deception cannot survive in equilibrium of a suitable mechanism.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Jackson, Bayesian Implementation, Econometrica 59 (1991)](https://doi.org/10.2307/2938265)
- [Postlewaite and Schmeidler, Implementation in differential information economies, Journal of Economic Theory 39 (1986), 14-33](https://doi.org/10.1016/0022-0531(86)90018-9)
