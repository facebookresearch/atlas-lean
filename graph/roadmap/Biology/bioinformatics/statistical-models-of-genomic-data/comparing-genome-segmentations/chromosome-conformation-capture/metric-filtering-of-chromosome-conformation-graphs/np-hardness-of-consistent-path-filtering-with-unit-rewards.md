# NP-hardness of consistent path filtering with unit rewards

Let $\kappa : \mathbb{N} \to \mathbb{N}$ satisfy $\kappa(n) \ge 2$ for every $n \ge 3$. The [unit-reward version of Consistent-$\kappa$-Paths](../../consistent-paths-unit-dec.md) asks, given a graph on $n$ vertices whose edges $e$ have lengths $d(e) \in \mathbb{N}$, and a threshold $\theta \in \mathbb{N}$, whether some set $S$ of at least $\theta$ edges is $\kappa(n)$-consistent: for every $e \in S$, every path of at most $\kappa(n)$ edges of $S$ joining the endpoints of $e$ has total length at least $d(e)$. Instances are read from bit strings through a fixed encoding; a bit string that decodes to no instance, or to a malformed one, is a no-instance.

**Theorem** (Duggal et al., Corollary 1). For every such $\kappa$, this decision problem is [NP-hard](../../../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md): every decision problem in NP has a polynomial-time many-one reduction to it.

So [consistent path filtering](np-hardness-of-consistent-path-filtering.md) remains NP-hard when all rewards are $1$. The constant functions $\kappa = k$ with $k \ge 2$ and the function $\kappa(n) = n - 1$ satisfy the condition. The theorem does not say that the problem is in NP.

## Informally uses

- [INDEPENDENT-SET is NP-hard](../../../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/ind-set-dec-np-hard.md)
- [Consistent filterings of the apex join](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/exists-is-consistent-edge-set-apex-join.md)

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller, C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8:8 (2013), Problem 1 (Eq 1) and Corollary 1, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033.
