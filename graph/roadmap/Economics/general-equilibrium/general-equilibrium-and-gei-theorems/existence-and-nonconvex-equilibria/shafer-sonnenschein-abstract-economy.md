# Shafer-Sonnenschein equilibrium of abstract economies

Shafer and Sonnenschein showed that an abstract economy has an equilibrium even when preferences are neither complete nor transitive, provided strategy sets are compact and convex, constraints are continuous and preferences have open graph.

**Setting.** Let $\Gamma=(X_i,A_i,P_i)_{i=1}^{n}$ be an abstract economy in the sense of the companion definition, with finitely many agents and $X_i\subseteq\mathbb{R}^{k_i}$.

**Theorem (Shafer and Sonnenschein 1975).** Suppose for every $i$:

- $X_i$ is nonempty, compact and convex;
- $A_i:X\rightrightarrows X_i$ is continuous (upper and lower hemicontinuous) with nonempty closed convex values;
- $P_i:X\rightrightarrows X_i$ has open graph in $X\times X_i$;
- $x_i\notin\operatorname{co}P_i(x)$ for every $x\in X$.

Then there is $x^*\in X$ with, for every $i$,

$$
x_i^*\in A_i(x^*)\quad\text{and}\quad A_i(x^*)\cap P_i(x^*)=\varnothing .
$$

## Depends on

[Abstract economy with non-ordered preferences](abstract-economy-nonordered-preferences.md)

## Proof depends on

None.

## Expansion

- Define $u_i(x,y_i)$ as the distance from $(x,y_i)$ to the closed complement of the graph of $P_i$; it is continuous and positive exactly when $y_i\in P_i(x)$.
- Let $F_i(x)=\arg\max_{y_i\in A_i(x)}u_i(x,y_i)$; by Berge's maximum theorem $F_i$ is upper hemicontinuous with nonempty compact values, and so is $\operatorname{co}F_i$.
- Apply Kakutani's theorem to $x\mapsto\prod_i\operatorname{co}F_i(x)$ to get $x^*$ with $x_i^*\in\operatorname{co}F_i(x^*)\subseteq A_i(x^*)$.
- If $A_i(x^*)\cap P_i(x^*)\neq\varnothing$, the maximum of $u_i$ is positive, so $F_i(x^*)\subseteq P_i(x^*)$ and $x_i^*\in\operatorname{co}P_i(x^*)$, a contradiction.

## Sources

- [Shafer and Sonnenschein (1975), Equilibrium in abstract economies without ordered preferences, Journal of Mathematical Economics 2, 345-348](https://doi.org/10.1016/0304-4068(75)90002-6)
