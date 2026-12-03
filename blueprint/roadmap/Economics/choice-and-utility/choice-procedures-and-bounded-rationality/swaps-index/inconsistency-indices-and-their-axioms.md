# Inconsistency indices and their axioms

Let $X$ be a finite set with $k \ge 1$ elements and let $O$ be the set of *observations* $(A, a)$ with $A \subseteq X$ and $a \in A$. A *collection of observations* is a function $f : O \to [0, \infty)$ with $\sum_{(A, a) \in O} f(A, a) = 1$; $F$ is the set of collections, a compact convex subset of $\mathbb R^O$ with the Euclidean topology, and $\mathbf 1_{(A, a)} \in F$ is the collection with all its mass on $(A, a)$. A *preference* is a strict linear order $P$ on $X$, $\mathcal P$ is the set of preferences, and $m(P, A)$ is the $P$-greatest element of a nonempty $A \subseteq X$. A collection $f$ is *rationalizable* if some $P \in \mathcal P$ has $f(A, a) > 0 \Rightarrow a = m(P, A)$.

Let $R$ be the set of collections $r$ for which there is $P \in \mathcal P$ with $r(A, m(P, A)) = 1/(2^k - 1)$ for every nonempty $A \subseteq X$ (and $r = 0$ on all other observations). This $P$ is unique and is written $P_r$, so $r \mapsto P_r$ is a bijection from $R$ onto $\mathcal P$. For $r \in R$, observations $(A, a), (B, b) \in O$ and $0 \le \varepsilon \le 1/(2(2^k - 1))$, the *perturbed collections* are

$$r^{\varepsilon}_{(A, a)} = r + \varepsilon \mathbf 1_{(A, a)} - \varepsilon \mathbf 1_{(A, m(P_r, A))}, \qquad r^{\varepsilon}_{(A, a), (B, b)} = r + \varepsilon \mathbf 1_{(A, a)} - \varepsilon \mathbf 1_{(A, m(P_r, A))} + \varepsilon \mathbf 1_{(B, b)} - \varepsilon \mathbf 1_{(B, m(P_r, B))},$$

both in $F$. For a permutation $\sigma$ of $X$ and $f \in F$, $\sigma(f) \in F$ is given by $\sigma(f)(A, a) = f(\sigma(A), \sigma(a))$.

An *inconsistency index* is a function $I : F \to [0, \infty)$. It may satisfy:

- *Continuity* (CONT): $I$ is continuous.
- *Rationality* (RAT): for every $f \in F$, $I(f) = 0$ if and only if $f$ is rationalizable.
- *Concavity* (CONC): $I(\alpha f + (1 - \alpha) g) \ge \alpha I(f) + (1 - \alpha) I(g)$ for all $f, g \in F$ and $\alpha \in [0, 1]$.
- *Piecewise linearity* (PWL): there are $|\mathcal P|$ subsets of $F$ whose union is $F$ such that $I(\alpha f + (1 - \alpha) g) = \alpha I(f) + (1 - \alpha) I(g)$ whenever $f$ and $g$ belong to the same subset and $\alpha \in [0, 1]$.
- *Ordinal consistency* (OC): for every $(A, a) \in O$ and all $r, \tilde r \in R$ with $r(\{x, y\}, x) = \tilde r(\{x, y\}, x)$ for all $x, y \in A$, $I(r^{\varepsilon}_{(A, a)}) = I(\tilde r^{\varepsilon}_{(A, a)})$ for every sufficiently small $\varepsilon > 0$.
- *Disjoint composition* (DC): for all $(A_1, a), (A_2, a) \in O$ with $A_1 \cap A_2 = \{a\}$ and every $r \in R$,

    $$I(r^{\varepsilon}_{(A_1 \cup A_2, a)}) = I(r^{\varepsilon}_{(A_1, a), (A_2, a)})$$

    for every sufficiently small $\varepsilon > 0$.

- *Neutrality* (NEU): $I(\sigma(f)) = I(f)$ for every permutation $\sigma$ of $X$ and every $f \in F$.

The *swaps index* is

$$I_S(f) = \min_{P \in \mathcal P} \sum_{(A, a) \in O} f(A, a)\, |\{x \in A : x \mathrel{P} a\}|,$$

as on the page [The swaps index recovers a monotone preference](swaps-index-recovers-monotone-preference.md).

## Depends on

- [The swaps index recovers a monotone preference](swaps-index-recovers-monotone-preference.md)

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Section II (observations, collections, preferences, $m(P, A)$, rationalizability, the set $R$ with footnote 7, inconsistency indices) and Section V (CONT, RAT, CONC, PWL, perturbed collections with footnote 19, OC, DC, permuted collections and NEU), pp. 1280–1281 and 1293–1295.
    - The page bounds $\varepsilon$ by $1/(2(2^k - 1))$, so that every perturbed collection, including a double perturbation within one menu, is a collection.
