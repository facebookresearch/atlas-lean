# Yannelis-Prabhakar maximal elements and equilibria in linear topological spaces

Yannelis and Prabhakar extended maximal-element and abstract-economy existence results to infinite-dimensional strategy spaces and countably many agents, assuming only open lower sections of preference and constraint maps.

**Setting.** A correspondence $\varphi:X\rightrightarrows Y$ has open lower sections if $\varphi^{-1}(y)=\{x\in X:y\in\varphi(x)\}$ is open in $X$ for every $y\in Y$.

**Theorem A (maximal elements).** Let $X$ be a nonempty compact convex subset of a Hausdorff linear topological space and $P:X\rightrightarrows X$ have open lower sections with $x\notin\operatorname{co}P(x)$ for all $x$. Then there is $x^*\in X$ with $P(x^*)=\varnothing$.

**Theorem B (Yannelis and Prabhakar 1983).** Let $\Gamma=(X_i,A_i,P_i)_{i\in I}$ be an abstract economy with a countable set $I$ of agents. Suppose for every $i$:

- $X_i$ is a nonempty compact convex metrizable subset of a Hausdorff locally convex linear topological space;
- $A_i$ has nonempty convex values and open lower sections, and its closure $\operatorname{cl}A_i:X\rightrightarrows X_i$ is upper hemicontinuous;
- $P_i$ has open lower sections and $x_i\notin\operatorname{co}P_i(x)$ for all $x\in X=\prod_i X_i$;
- the set $\{x\in X:A_i(x)\cap P_i(x)\neq\varnothing\}$ is open in $X$.

Then there is $x^*\in X$ with, for every $i\in I$,

$$
x_i^*\in\operatorname{cl}A_i(x^*)\quad\text{and}\quad A_i(x^*)\cap P_i(x^*)=\varnothing .
$$

## Depends on

[Abstract economy with non-ordered preferences](abstract-economy-nonordered-preferences.md)

## Proof depends on

None.

## Expansion

- Prove Theorem A by contradiction: the open sets $P^{-1}(y)$ would cover $X$; take a finite subcover and a continuous partition of unity, giving a continuous selection of $\operatorname{co}P$ with a Brouwer fixed point.
- For Theorem B, on the open set where $A_i\cap P_i\neq\varnothing$ take a continuous selection of $\operatorname{co}(A_i\cap P_i)$ (Browder selection), and use $\operatorname{cl}A_i$ elsewhere.
- Apply the Fan-Glicksberg fixed point theorem on the countable product, which is compact convex and metrizable, and derive the equilibrium conditions from irreflexivity.

## Sources

- [Yannelis and Prabhakar (1983), Existence of maximal elements and equilibria in linear topological spaces, Journal of Mathematical Economics 12, 233-245](https://doi.org/10.1016/0304-4068(83)90041-1)
