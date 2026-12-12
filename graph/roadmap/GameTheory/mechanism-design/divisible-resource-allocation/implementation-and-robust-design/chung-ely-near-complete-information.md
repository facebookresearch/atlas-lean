# Undominated Nash implementation is not robust

Chung and Ely showed that the permissive results for undominated Nash implementation rely on exact complete information: if a mechanism keeps implementing a social choice function in undominated Bayesian equilibria under every small incomplete-information perturbation, the function must already be Maskin monotone.

**Setting.** There are $n\ge 2$ agents, a finite outcome set $A$ and a finite set of states $\Theta$ with complete and transitive preferences $R_i(\theta)$ represented by utilities $u_i(\cdot,\theta)$, by whose expectations types compare messages at the interim stage; $f:\Theta\to A$ is a social choice function and $\Gamma=(M,g)$ a mechanism. An $\varepsilon$-perturbation is a finite common-prior type space: finite type sets $T_i$, a prior $\mu$ on $\Theta\times T$ under which every type has positive probability, and signal maps $s_i:T_i\to\Theta$ such that

$$
\mu\bigl\{(\theta,t):s_i(t_i)=\theta\ \text{for all }i\bigr\}\ge 1-\varepsilon .
$$

In $\Gamma$ played on such a perturbation, an undominated Bayesian equilibrium is a Bayesian equilibrium in which no type uses a message weakly dominated at the interim stage. The mechanism robustly implements $f$ if it implements $f$ in undominated Nash equilibrium under complete information, every $\varepsilon$-perturbation with $\varepsilon$ small enough has an undominated Bayesian equilibrium, and for every sequence of $\varepsilon_k$-perturbations with $\varepsilon_k\to 0$ and every undominated Bayesian equilibrium $\sigma^k$,

$$
\mu_k\bigl\{(\theta,t):g(\sigma^k(t))=f(\theta)\bigr\}\longrightarrow 1 .
$$

Existence is part of the requirement, because a mechanism without undominated equilibria, such as a game in which the higher of two announced numbers wins, would satisfy the limit condition for every $f$.

**Theorem (Chung and Ely 2003).** If some mechanism robustly implements $f$ in undominated Bayesian equilibrium in this sense, then $f$ is Maskin monotone: whenever $\{b:f(\theta)\,R_i(\theta)\,b\}\subseteq\{b:f(\theta)\,R_i(\theta')\,b\}$ for every $i$, $f(\theta')=f(\theta)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Suppose monotonicity fails at $(\theta,\theta')$: every agent's lower contour set of $f(\theta)$ only grows from $\theta$ to $\theta'$, yet $f(\theta')\ne f(\theta)$.
- Construct perturbations in which, at $\theta'$, each agent assigns small probability to others believing the state is $\theta$, chaining beliefs so that playing the $\theta$-equilibrium messages is never weakly dominated at $\theta'$.
- Since $f(\theta)$ is weakly preferred at $\theta'$ to anything attainable by deviation, these messages form an undominated Bayesian equilibrium with outcome $f(\theta)$ at $\theta'$ with probability bounded away from zero, contradicting robust implementation.

## Sources

- [Chung and Ely, Implementation with Near-Complete Information, Econometrica 71 (2003), 857-871](https://doi.org/10.1111/1468-0262.00428)
