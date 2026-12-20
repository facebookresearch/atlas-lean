# Galichon-Henry sharp identified set via Choquet capacity and optimal transport

Galichon and Henry characterized the sharp identified set of models predicting a set of outcomes for each unobservable, such as games with multiple equilibria, by Artstein capacity inequalities, equivalently by a zero optimal transport cost, reducible to a core-determining class.

**Setting.** A finite outcome space $\mathcal Y$ with observed law $P$ (conditioning on covariates is suppressed); a latent $U$ in a Polish space $\mathcal U$ with law $\nu_\theta$; a measurable correspondence $G(\cdot,\theta):\mathcal U\rightrightarrows\mathcal Y$ with nonempty values. The model says $Y\in G(U,\theta)$ almost surely for some joint law of $(Y,U)$ with marginals $P$ and $\nu_\theta$, with no selection rule. Let $G^{-1}(A,\theta)=\{u:G(u,\theta)\cap A\neq\emptyset\}$.

**Theorem (Galichon and Henry 2011).** The following are equivalent: (i) $\theta$ is in the sharp identified set; (ii) Artstein's inequalities hold,

$$
P(A)\le\nu_\theta\big(G^{-1}(A,\theta)\big)\qquad\text{for all } A\subseteq\mathcal Y;
$$

(iii) the optimal transport problem with cost $1\{y\notin G(u,\theta)\}$ between $P$ and $\nu_\theta$ has value zero. The map $A\mapsto\nu_\theta(G^{-1}(A,\theta))$ is a Choquet capacity, and the inequalities in (ii) need only be checked on a core-determining class of subsets, which can be much smaller than the power set.

## Expansion

- Show (i) is the existence of a coupling supported on the graph of $G$.
- Apply Kantorovich duality to the zero-one cost to obtain the supremum of $P(A)-\nu_\theta(G^{-1}(A,\theta))$ over sets, proving the equivalence of (ii) and (iii) with existence of the coupling.
- Characterize core-determining classes via the structure of the correspondence and verify them in entry games.

## Depends on

- [Identified set and sharpness](identified-set-and-sharp-bounds.md)
- [Random closed sets, selections and Aumann expectation](random-set-aumann-expectation.md)

## Proof depends on

None.

## Sources

- [A. Galichon and M. Henry, Set Identification in Models with Multiple Equilibria, Review of Economic Studies 78 (2011), 1264-1298](https://doi.org/10.1093/restud/rdr008)
