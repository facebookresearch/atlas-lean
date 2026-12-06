# Tarski's alternative: amenability, paradoxicality, and the Banach–Tarski paradox

A group action $G \curvearrowright X$ on a nonempty set $X$ admits a $G$-invariant finitely additive probability measure on $\mathcal{P}(X)$ if and only if $X$ is not $G$-paradoxical; in particular, a discrete group is non-amenable if and only if it is paradoxical, explaining the Banach–Tarski paradox via $F_2 \hookrightarrow \mathrm{SO}(3)$.

**Theorem (Tarski's Alternative, 1938; Wagon, Corollary 9.2 and Theorem 10.11).** Let a group $G$ act on a nonempty set $X$. Then exactly one of the following holds:

1. $X$ is $G$-paradoxical; or
2. There exists a $G$-invariant finitely additive probability measure $\mu : \mathcal{P}(X) \to [0, 1]$ with $\mu(X) = 1$.

**Corollaries.**

1. (**Amenability vs. paradoxicality.**) A discrete group $G$ is amenable (equivalently admits Følner sets) if and only if $G$ is **not** paradoxical.
2. (**Geometric origin of Banach–Tarski.**) The rotation group $\mathrm{SO}(3)$ contains a free subgroup $F_2$ (Hausdorff's paradoxical rotations), so $\mathrm{SO}(3)$ is non-amenable and paradoxical; lifting the paradoxical decomposition of $F_2$ along orbits of $S^2$ (absorbing the countable set of fixed points of nontrivial rotations) yields the Banach–Tarski paradoxical decomposition of the closed unit ball $B^3 \subseteq \mathbb{R}^3$. By contrast, $\mathrm{Isom}(\mathbb{R}^2) = \mathrm{O}(2) \ltimes \mathbb{R}^2$ is solvable, hence amenable, so no Banach–Tarski paradox exists in $\mathbb{R}^2$.

**Proof outline (Tarski).** Clearly (1) and (2) are mutually exclusive, since a $G$-invariant probability measure would satisfy

$$
1 = \mu(X) \ge \sum_i \mu(A_i) + \sum_j \mu(B_j) = \sum_i \mu(g_i A_i) + \sum_j \mu(h_j B_j) \ge 2.
$$

Conversely, if $X$ is not $G$-paradoxical, then in Tarski's equidecomposability semigroup $S(X, G)$ the relation $(n+1)[X] \le n[X]$ fails for all $n \ge 1$; Tarski's semigroup extension theorem (via Hahn–Banach / Zorn's lemma) produces an additive functional $S(X, G) \to [0, \infty]$ normalizing $[X] \mapsto 1$, which restricts to a $G$-invariant probability measure on $\mathcal{P}(X)$.

## Depends on

- [Paradoxical decomposition of a group action](paradoxical-decomposition-of-a-group-action.md)
- [Amenable group](../../amenable-groups/is-amenable.md)
- [Følner sets characterize amenability](../../amenable-groups/invariant-means-and-the-folner-condition.md)
- [Banach–Tarski paradox for the closed unit ball](../../../../MeasureTheory/measures/banach-tarski-paradox/banach-tarski-closed-ball-unit.md)

## Proof depends on

- [Paradoxical decomposition of a group action](paradoxical-decomposition-of-a-group-action.md)
- [Amenable group](../../amenable-groups/is-amenable.md)
- [Følner sets characterize amenability](../../amenable-groups/invariant-means-and-the-folner-condition.md)
- [Banach–Tarski paradox for the closed unit ball](../../../../MeasureTheory/measures/banach-tarski-paradox/banach-tarski-closed-ball-unit.md)

## Sources

- Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fundamenta Mathematicae 31 (1938), 207–223, [DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223).
- Stan Wagon, *The Banach–Tarski Paradox*, Cambridge University Press, 1993, [DOI 10.1017/CBO9780511609596](https://doi.org/10.1017/CBO9780511609596), Chapters 9 and 10 (Corollary 9.2 and Theorem 10.11).
- Stefan Banach and Alfred Tarski, *Sur la décomposition des ensembles de points en parties respectivement congruentes*, Fundamenta Mathematicae 6 (1924), 244–277, [DOI 10.4064/fm-6-1-244-277](https://doi.org/10.4064/fm-6-1-244-277).
