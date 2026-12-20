# Conditions on branch choice functions in matching with contracts

Let $X$ be a finite set of contracts, and let $b(x)$ be the branch named by a contract $x$. Fix a branch $b$ and write $X_b = \{x \in X : b(x) = b\}$. A *choice function* for $b$ assigns a finite set $C_b(Y)$ of contracts to each finite offer set $Y$. For every $Y \subseteq X$, including the empty set, it must satisfy

$$
C_b(Y) \subseteq Y \cap X_b.
$$

There is no restriction on its values for $Y$ not contained in $X$.

## Conditions on branch choice

The three rejection tests are [substitutability](substitutability.md), [unilateral substitutability](unilateral-substitutability.md) and [bilateral substitutability](bilateral-substitutability.md). See the implications [from substitutability to unilateral substitutability](substitutable-implies-unilateral.md) and [from unilateral to bilateral substitutability](unilateral-implies-bilateral.md). The other conditions are the [law of aggregate demand](branch-aggregate-demand.md) and [irrelevance of rejected contracts](branch-irrelevance.md).

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 2.2, Definitions 1–4, and footnote 17. <https://doi.org/10.3982/TE1839>
