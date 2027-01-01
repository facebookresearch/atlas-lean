# McAfee-Reny approximate surplus extraction

McAfee and Reny extended Crémer–McLean full extraction to continuous types: when no type's belief about others is a mixture of the types' beliefs except in the trivial way, side bets on others' reports let a designer extract all informational rents up to any small amount.

**Setting.** There are $n\ge 2$ agents. Agent $i$ has types in a compact metric space $T_i$, and its beliefs are a continuous map $t_i\mapsto\pi_i(\cdot\mid t_i)$ into the probability measures on $T_{-i}=\prod_{j\ne i}T_j$ with the weak-star topology. Assume, for every $i$, every $t_i$ and every probability measure $\mu$ on $T_i$,

$$
\pi_i(\cdot\mid t_i)=\int_{T_i}\pi_i(\cdot\mid s_i)\,\mu(ds_i)\quad\text{only if}\quad\mu=\delta_{t_i}.
$$

Assume utility is quasilinear in monetary payments. Fix a base mechanism with a Bayesian equilibrium in which type $t_i$ obtains finite interim payoff $U_i(t_i)\ge 0$, continuous in $t_i$. Collect the additional reports privately and do not disclose reports or side payments to the agents before all actions in the base mechanism are complete.

**Theorem (McAfee and Reny 1992).** Under these assumptions, for every $\varepsilon>0$ there are bounded measurable side payments $z_i:T_i\times T_{-i}\to\mathbb{R}$ such that the augmented mechanism, in which agents first report types privately, then the base mechanism is played, and agent $i$ pays $z_i(\hat t_i,\hat t_{-i})$ after all its actions are complete, has a Bayesian equilibrium with truthful reports followed by the base equilibrium in which every type satisfies

$$
0\le U_i(t_i)-\int z_i(t_i,t_{-i})\,\pi_i(dt_{-i}\mid t_i)\le\varepsilon .
$$

**Remark.** With finitely many types the hypothesis is the [Cremer-McLean spanning condition](cremer-mclean-spanning-condition.md), under which rents can be extracted exactly.

**Remark.** It is not enough that $\pi_i(\cdot\mid t_i)$ lies outside the closed convex hull of the beliefs of the types outside each neighborhood of $t_i$. Let $n=2$, let both type sets be $\{0\}\cup\{1/j:j\ge1\}$, let $p$ give mass $2^{-j}$ to $1/j$, and let type $0$ have the belief $p$ and type $1/j$ the belief $\frac j{j+1}p+\frac1{j+1}\delta_{1/j}$. This weaker condition holds, but $p$ is the mixture of the beliefs of the types $1/j$ with the weights $\frac{j+1}3\,2^{-j}$. If $U_i$ is $1$ at the type $1$ and $0$ at all others, the expected charge of type $0$ would have to be at least $\frac13-\varepsilon$, although this type has no rent to give up.

## Depends on

- [Cremer-McLean spanning condition](cremer-mclean-spanning-condition.md)

## Proof depends on

None.

## Expansion

- Fix a type $s_i$. The pairs $\bigl(\int\pi_i(\cdot\mid t)\,\mu(dt),\int(U_i-\varepsilon)\,d\mu\bigr)$, with $\mu$ a probability measure on $T_i$, form a compact convex set. By the assumption its only point over $\pi_i(\cdot\mid s_i)$ has the height $U_i(s_i)-\varepsilon$. Separate this set from the vertical ray above the height $U_i(s_i)-\frac\varepsilon2$. This gives a continuous bet $z$ on $T_{-i}$ whose expected charge is at least $U_i-\varepsilon$ for every type and equals $U_i(s_i)-\frac\varepsilon2$ for $s_i$.
- Near $s_i$ this charge is still at most $U_i$. By compactness finitely many such bets cover $T_i$; they form a finite menu of charges.
- To a report assign the bet of the menu with the smallest expected charge for the reported type, with a fixed rule for ties. Truthful reporting is then an exact best response, and the expected charge lies between $U_i-\varepsilon$ and $U_i$, which leaves net rents in $[0,\varepsilon]$.

## Sources

- [McAfee and Reny, Correlated Information and Mechanism Design, Econometrica 60 (1992)](https://doi.org/10.2307/2951601)
