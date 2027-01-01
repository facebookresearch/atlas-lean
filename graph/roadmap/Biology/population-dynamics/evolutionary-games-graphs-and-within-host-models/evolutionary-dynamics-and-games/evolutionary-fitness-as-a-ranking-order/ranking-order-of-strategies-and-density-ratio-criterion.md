# Evolutionary fitness as a ranking order of strategies

Let $V$ be a topological space of strategies with a σ-algebra, and let $\mu_t$, for $t$ in a preordered set of times,
be measures on $V$, $\mu_t(A)$ being the presence of the set $A$ of strategies at time $t$. A function
$J : V \to \mathbb{R}$ is an **evolutionary fitness** if, for all strategies $v$ and $w$, $J(w) < J(v)$ implies that $v$
is better than $w$ in the [ranking order of strategies](strategy-better.md): some measurable neighbourhood of $v$ is
[strongly better](strongly-better.md) than some measurable neighbourhood of $w$.

## Remarks

The source's claims beyond the statement above.

The source defines $A \succ B$ by $\lim_{t \to \infty} \mu^{(t)}(B)/\mu^{(t)}(A) = 0$ (Definition 2, p. 4679), which presupposes $\mu^{(t)}(A) \ne 0$ for large $t$ and leaves it implicit; it shows that the relation is transitive and that ($A \succ B$) and ($B \succ A$) cannot both hold, so that it is a partial ranking order (p. 4679). A set A counts as strongly better than a set B when $A \succ B$ and $A' \succ B$ for every μ-nonzero subset $A'$ of A, and the strong ranking is transitive and anti-symmetric (Definition 3, p. 4680). The ranking of strategies requires every neighbourhood of the elements v and w to be μ-nonzero (Definition 4, p. 4681), and the survival of the global maximisers is the remark after Definition 5 (p. 4681).

The source states the density criterion for a measure $\mu^*$ held fixed (Assumption 5, p. 4682; Theorem 1, p. 4683). Its proof writes $\mu^*(O(w)) = \alpha > 0$ and concludes from $\mu^{(t)}(O(w))/\mu^{(t)}(A) < \varepsilon\alpha/\gamma$ that the ratio becomes arbitrarily small (Appendix A, pp. 4695–4696), treating $\alpha$ as a finite number, and so leaves implicit that $\mu^*$ is finite near $w$; the page of the [density criterion](better-strategy-of-uniform-density-ratio.md) states this as a hypothesis.

## Sources

- O. Kuzenkov, A. Morozov, *Towards the construction of a mathematically rigorous framework for the modelling of evolutionary fitness*, Bull. Math. Biol. 81 (2019), 4675–4700 (Definitions 2–5, pp. 4679–4681, and the remarks after Definition 5). <https://doi.org/10.1007/s11538-019-00602-3> (PMCID: PMC6874698)
