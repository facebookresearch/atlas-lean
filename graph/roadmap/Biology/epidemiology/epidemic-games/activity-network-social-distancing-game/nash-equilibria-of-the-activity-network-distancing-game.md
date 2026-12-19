# Nash equilibria of the activity-network distancing game

**Game.** Let $V = \{1,\dots,n\}$ be a set of activities with contact values $\alpha_i > 0$ and symmetric connectivity matrix $A$ ($A_{ii} = 1$; $A_{ij} = 1$ if individuals in activities $i$ and $j$ meet, else $0$). Define the weighted connectivity matrix

$$A^{\alpha}_{ij} = A_{ij}\,\frac{\alpha_i + \alpha_j}{2}, \qquad A^{\alpha} = \tfrac12 (AW + WA), \quad W = \mathrm{diag}(\alpha).$$

A strategy is a point $x$ of the simplex $S = \{x \in \mathbb{R}^n_{\ge 0} : \sum_i x_i = 1\}$, with $x_i$ the frequency of participation in activity $i$. An individual with strategy $x$ in a population with average strategy $y$ makes $x^{\top}A^{\alpha}y$ social contacts, and seeks to minimise it. A strategy $x^* \in S$ is a (symmetric) Nash equilibrium if $x^{\top}A^{\alpha}x^* \ge x^{*\top}A^{\alpha}x^*$ for all $x \in S$.

**Theorem 1 (equilibrium conditions).** With $p_i(x) = \sum_j A^{\alpha}_{ij}x_j$, $x^*$ is a Nash equilibrium if and only if there is a scalar $\lambda^*$ with

$$p_i(x^*) = \lambda^* \text{ whenever } x_i^* > 0, \qquad p_i(x^*) \ge \lambda^* \text{ whenever } x_i^* = 0.$$

Then $\lambda^* = x^{*\top}A^{\alpha}x^*$ is the equilibrium number of contacts.

**Theorem 2 (independent regular groups).** Let $V_1^*,\ldots,V_m^*$ be activity groups with no connections between different groups, and let $V^*=\bigcup_i V_i^*$. Each activity in $V_i^*$ is connected to exactly $r_i$ other activities in that group and has contact value $\alpha_i$; let $m_i=|V_i^*|$. Empty groups are allowed and contribute zero to the normalization sum and have total zero. For any $x$ that vanishes off $V^*$ and any $\lambda$, an activity $j\in V_i^*$ has $p_j(x)=\lambda$ if and only if

$$x_j+\sum_{k\in V_i^*,\ k\ne j,\ A_{jk}=1}x_k=\frac{\lambda}{\alpha_i}.$$

If $V^*\ne\varnothing$ and $1/\lambda^*=\sum_i m_i/(\alpha_i(r_i+1))$, then the vector that vanishes off $V^*$ and equals $\lambda^*/(\alpha_i(r_i+1))$ on $V_i^*$ is positive on $V^*$ and satisfies these equations with $\lambda=\lambda^*$. Any $x^*$ vanishing off $V^*$, positive on it and satisfying these equations has group totals $\sum_{j\in V_i^*}x_j^*=\lambda^*m_i/(\alpha_i(r_i+1))$ and lies in $S$. If also $p_j(x^*)\ge\lambda^*$ for all $j\notin V^*$, then $x^*$ is a Nash equilibrium with $\lambda^*$ contacts, and every activity outside $V^*$ is connected to one inside it.

For a nonempty set $V^*$ of pairwise unconnected activities, take $1/\lambda^*=\sum_{j\in V^*}1/\alpha_j$. For a vector vanishing off $V^*$, the equations $p_j(x^*)=\lambda^*$ on $V^*$ are equivalent to $x_j^*=\lambda^*/\alpha_j$ on $V^*$. Such a vector lies in $S$ and is a Nash equilibrium with $\lambda^*$ contacts if $p_j(x^*)\ge\lambda^*$ off $V^*$.

## Expansion

Theorem 1 is the Karush–Kuhn–Tucker condition for minimising the linear function $x \mapsto x^{\top}A^{\alpha}x^*$ over the simplex: a mixed strategy is a best response exactly when all activities it uses give the same, minimal, contact payoff. In Theorem 2, an activity $j \in V_i^*$ meets only its own group, so $p_j(x^*) = \alpha_i\,(x_j^* + \sum_{k \sim j} x_k^*)$; summing the equalities $p_j(x^*) = \lambda^*$ over the $m_i$ activities of a regular group counts each group member $r_i + 1$ times, giving $\alpha_i(r_i+1)\sum_{j \in V_i^*}x_j^* = \lambda^* m_i$, and normalising over all groups fixes $\lambda^*$. The converse fails: the group totals alone do not make the payoffs equal. On a 4-cycle with $\alpha \equiv 1$ (so $\lambda^* = 3/4$), $x^* = (0.4, 0.1, 0.4, 0.1)$ has the right total but payoffs $(0.6, 0.9, 0.6, 0.9)$, so it is not an equilibrium; this is why the theorem imposes $p_j(x^*) = \lambda^*$ on each activity of $V^*$, as the source's proof does. Equilibrium contacts are therefore a harmonic-type mean of the group contact values: concentrating participation in many disconnected, low-contact activities lowers $\lambda^*$.

## Sources

- Z. Wu, "Social distancing is a social dilemma game played by every individual against his/her population", PLoS ONE 16 (2021) e0255543, Methods, Theorems 1–2, <https://doi.org/10.1371/journal.pone.0255543>, PMCID PMC8328347.
