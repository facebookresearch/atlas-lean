# Unilateral and bilateral substitutes for matching with contracts

Unilateral substitutes and bilateral substitutes relax the Hatfield–Milgrom substitutability condition on hospital choice functions over contracts while remaining sufficient for existence of stable allocations via the cumulative-offer process.

Let $D$ and $H$ be finite disjoint sets of doctors and hospitals, let $X$ be a finite set of bilateral contracts (each $x \in X$ naming one doctor $d(x) \in D$ and one hospital $h(x) \in H$), and let each hospital $h \in H$ have a strict preference ordering over feasible subsets of its contracts $X_h$ (containing at most one contract per doctor), inducing its choice function $C_h : \mathcal{P}(X_h) \to \mathcal{P}(X_h)$ (which automatically satisfies irrelevance of rejected contracts).

- $C_h$ satisfies **substitutes** (Hatfield–Milgrom 2005; Hatfield–Kojima Definition 2) if $x \in C_h(Y \cup \{x, z\}) \implies x \in C_h(Y \cup \{x\})$ for all $Y \subseteq X_h$ and $x, z \in X_h$.
- $C_h$ satisfies **unilateral substitutes** (Hatfield–Kojima 2010, Definition 5) if whenever $z \in X_h$ is rejected from $Y \cup \{z\}$ and doctor $d(z)$ has no contract in $Y$, adding another contract $x$ never causes $z$ to be chosen: for all $Y \subseteq X_h$ and $x, z \in X_h$ with $d(z) \notin d(Y)$,

    $$
    z \notin C_h(Y \cup \{z\}) \implies z \notin C_h(Y \cup \{x, z\}).
    $$

- $C_h$ satisfies **bilateral substitutes** (Hatfield–Kojima 2010, Definition 3) if the same implication holds whenever neither $d(x)$ nor $d(z)$ already appears in $Y$ ($d(x), d(z) \notin d(Y)$).

Every substitutes choice function satisfies unilateral substitutes, and every unilateral substitutes choice function satisfies bilateral substitutes; both inclusions are strict.

## Depends on

None.

## Proof depends on

None.

## Sources

- John William Hatfield and Fuhito Kojima, "Substitutes and stability for matching with contracts", *Journal of Economic Theory* 145(5):1704–1723, 2010, [doi:10.1016/j.jet.2010.01.007](https://doi.org/10.1016/j.jet.2010.01.007), Section 3 (Definition 3, p. 1709) and Section 4 (Definition 5, p. 1715).
- John William Hatfield and Paul R. Milgrom, "Matching with Contracts", *American Economic Review* 95(4):913–935, 2005, [doi:10.1257/0002828054825466](https://doi.org/10.1257/0002828054825466), Section II (pp. 915–918).
