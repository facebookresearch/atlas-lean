# Shapley's existence of the NTU lambda-transfer value

Shapley extended his value to games without transferable utility by rescaling utilities with weights until the transferable-utility Shapley value of the weighted game becomes feasible, and proved that such weights and payoffs always exist.

**Setting.** Let $N$ be a nonempty finite player set. An NTU game assigns to each nonempty $S\subseteq N$ a nonempty compact convex set $V(S)\subseteq\mathbb{R}^S$ (feasible payoff vectors are taken up to the comprehensive hull). For $\lambda$ in the simplex $\Delta^N=\{\lambda\in\mathbb{R}^N_{\ge 0}:\sum_i\lambda_i=1\}$ define the transfer game

$$
v_\lambda(S)=\max\Bigl\{\sum_{i\in S}\lambda_i y_i: y\in V(S)\Bigr\},\qquad v_\lambda(\emptyset)=0 .
$$

A vector $x\in V(N)$ is a Shapley NTU value (lambda-transfer value) if for some $\lambda\in\Delta^N$

$$
\lambda_i x_i=\mathrm{Sh}_i(v_\lambda)\qquad\text{for all }i\in N .
$$

**Theorem (Shapley 1969).** Every NTU game with nonempty compact convex coalition sets has a Shapley NTU value: there exist $\lambda\in\Delta^N$ and $x\in V(N)$ with $\lambda_ix_i=\mathrm{Sh}_i(v_\lambda)$ for all $i$.

**Conventions.** The weights may have zero coordinates in general; when the Pareto boundary of $V(N)$ is smooth with strictly positive normals, the weights can be taken strictly positive. For TU games (half-space coalition sets) the value reduces to the Shapley value with equal weights.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Compactness and convexity make $v_\lambda$ continuous in $\lambda$ and give, for each $\lambda$, a nonempty compact convex set of maximizers in $V(N)$.
- Define a correspondence on $\Delta^N$ that raises weights of players whose Shapley share exceeds what $\lambda$-efficient points of $V(N)$ deliver and lowers the others.
- Apply Kakutani's fixed-point theorem; at a fixed point the weighted Shapley shares are attained by some $x\in V(N)$.

## Sources

- Shapley, L. S. (1969). Utility comparison and the theory of games. In La Decision: Agregation et Dynamique des Ordres de Preference, Editions du CNRS, Paris, 251-263. No stable digital record of this chapter is available.
- Related record (not the original paper): Aumann, R. J. (1985). An axiomatization of the non-transferable utility value. Econometrica 53, 599-612, which studies this value. [doi:10.2307/1911661](https://doi.org/10.2307/1911661)
