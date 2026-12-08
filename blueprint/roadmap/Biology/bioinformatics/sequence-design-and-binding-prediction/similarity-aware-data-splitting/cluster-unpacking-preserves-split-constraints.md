# Cluster unpacking preserves split constraints

This page is about the cluster reduction of DataSAIL. The data elements are grouped into clusters, a split of the clusters is computed, and this split is unpacked to the original elements. The question is which constraints of $(k, R, C)$-DataSAIL carry over from the cluster split to the unpacked split.

**Setting.** An instance of the $(k, R, C)$-DataSAIL problem: data elements $\mathcal D$, each with an entity type $t(x) \in [R] = \{1, \dots, R\}$, a cardinality $\kappa(x) \in \mathbb N_{\ge 1}$ and a set of classes $\sigma(x) \subseteq [C]$; a similarity $\mathrm{sim}$; split fractions $s_i \in (0, 1)$ with $\sum_{i=1}^{k} s_i = 1$; and tolerances $\epsilon, \delta$. Write $n_r = \sum_{t(x) = r} \kappa(x)$ and $n_r^c = \sum_{t(x) = r,\ c \in \sigma(x)} \kappa(x)$. A split $\pi : \mathcal D \to [k]$ satisfies the size constraints if $\sum_{\pi(x) = i,\ t(x) = r} \kappa(x) \ge (1 - \epsilon)\, s_i\, n_r$ for all folds $i$ and types $r$, and the stratification constraints if $\sum_{\pi(x) = i,\ t(x) = r,\ c \in \sigma(x)} \kappa(x) \ge (1 - \delta)\, s_i\, n_r^c$ for all folds $i$, types $r$ and classes $c$. Its leakage is $L(\pi) = \sum_{\{x, x'\}} [\pi(x) \ne \pi(x')]\,\mathrm{sim}(x, x')\,\kappa(x)\kappa(x')$, summed over unordered pairs, with $[\cdot]$ the Iverson bracket.

**Cluster reduction.** Cluster the elements of each entity type into $K$ clusters, treat each cluster $A$ as one element of the type of its members with $\kappa_{\mathcal C}(A) = \sum_{x \in A} \kappa(x)$, per-class cardinalities $\kappa^c_{\mathcal C}(A) = \sum_{x \in A,\ c \in \sigma(x)} \kappa(x)$ used in place of $\kappa$ in the stratification constraints, and a linkage similarity $\mathrm{sim}_{\mathcal C}$ (average, single or complete linkage of the members' similarities; similarities between clusters of different types set to $0$). In the cluster instance, $n_r$ and $n_r^c$ are computed from $\kappa_{\mathcal C}$ and $\kappa^c_{\mathcal C}$. Solve the constant-size ILP for a cluster split $\pi_{\mathcal C}$, and unpack by $\pi(x) = \pi_{\mathcal C}(A)$ for $x \in A$. For two-dimensional data (drug-target pairs), a measured pair is assigned to fold $i$ only if both of its entities are in fold $i$ and is discarded otherwise.

**Theorem.** Because cardinalities add, the unpacked split satisfies the same size constraints as the cluster split, and, with the per-class cardinalities, the same stratification constraints.

With a single class set per cluster, such as the union of its members' classes, the stratification constraints are not preserved; the source claims both without this refinement.

## Depends on

- [NP-hardness of leakage-minimizing data splitting](np-hardness-of-leakage-minimizing-data-splitting.md)
- [ILP formulation of (k, R, C)-DataSAIL](ilp-formulation-of-k-r-c-datasail.md)

## Proof depends on

None.

## Expansion

With clusters as elements and ILP objective weight $w_{AA'} = \mathrm{sim}_{\mathcal C}(A, A')\,\kappa_{\mathcal C}(A)\,\kappa_{\mathcal C}(A')$, the cluster objective equals the leakage of the unpacked split exactly when $\mathrm{sim}_{\mathcal C}(A, A') = \sum_{x \in A,\, x' \in A'} \mathrm{sim}(x,x')\kappa(x)\kappa(x')/(\kappa_{\mathcal C}(A)\kappa_{\mathcal C}(A'))$, the $\kappa$-weighted average linkage; with single or complete linkage (also offered by the source) the objective only bounds the unpacked leakage from above or below.

The reduction trades optimality for tractability: the exact problem is NP-hard, while a $K$-cluster instance has a bounded number of variables independent of the dataset size. Splits computed this way keep similar sequences or scaffolds in the same fold, so test performance measures generalization to dissimilar molecules rather than recall of near-duplicates.

## Sources

- R. Joeres, D. B. Blumenthal, O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), section "Implementation details", <https://doi.org/10.1038/s41467-025-58606-8>, PMCID PMC11978981.
