# Abstract economy with non-ordered preferences

An abstract economy, or generalized game, lets each agent's feasible strategies depend on the others' choices and describes tastes by a strict-preference correspondence that need not come from a complete or transitive order.

**Setting.** Let $I=\{1,\dots,n\}$ be a finite set of agents. Agent $i$ has a nonempty strategy set $X_i$, a subset of a real topological vector space $E_i$, and $X=\prod_{i\in I}X_i$ is the set of strategy profiles. For $x\in X$ write $x=(x_i,x_{-i})$.

**Definition (Abstract economy).** An abstract economy is a family $\Gamma=(X_i,A_i,P_i)_{i\in I}$ where

- $A_i:X\rightrightarrows X_i$ is the constraint correspondence: $A_i(x)$ is the set of strategies feasible for $i$ when the profile is $x$;
- $P_i:X\rightrightarrows X_i$ is the strict-preference correspondence: $P_i(x)$ is the set of strategies that $i$ strictly prefers to $x_i$ when the others play $x_{-i}$.

Preferences are called non-ordered because $P_i$ is not required to be the strict part of a complete preorder. The standing irreflexivity convention is $x_i\notin P_i(x)$; in convex settings one asks the stronger condition $x_i\notin\operatorname{co}P_i(x)$ for every $x\in X$.

**Definition (Equilibrium).** A profile $x^*\in X$ is an equilibrium of $\Gamma$ if for every $i\in I$

$$
x_i^*\in A_i(x^*)\quad\text{and}\quad A_i(x^*)\cap P_i(x^*)=\varnothing .
$$

If $A_i(x)=X_i$ for all $x$, an equilibrium is a Nash equilibrium of the game with preference correspondences $P_i$. If $P_i(x)=\{y_i\in X_i:u_i(y_i,x_{-i})>u_i(x)\}$ for real functions $u_i$, the definition reduces to Debreu's social equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Shafer and Sonnenschein (1975), Equilibrium in abstract economies without ordered preferences, Journal of Mathematical Economics 2, 345-348](https://doi.org/10.1016/0304-4068(75)90002-6)
