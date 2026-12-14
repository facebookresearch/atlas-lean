# Jha-Suciu: knowledge compilation meets database theory

For unions of conjunctive queries without constants, lineages have OBDDs of size polynomial in the domain exactly when the minimized query is inversion-free, while some queries tractable by lifted inference have lineages needing FBDDs and decision-DNNFs of size exponential in a power of the domain.

**Theorem (Jha and Suciu, 2013; Beame, Li, Roy and Suciu, 2017).** Let $Q$ be a Boolean union of conjunctive queries without constants, fixed throughout, and normalized: each disjunct is replaced by its core and redundant disjuncts (those contained in another) are removed, which yields a query equivalent to $Q$ and unique up to isomorphism; *inversion-freeness* is evaluated on this normalized form, with inversions as defined by Jha and Suciu (a chain of unifiable atoms along which the hierarchy order between two variables is reversed). For a database $D$, the *lineage* $\Phi_Q^D$ is the Boolean function on one variable per tuple of $D$ that is true exactly for the subsets of $D$ satisfying $Q$. Let $n$ be the size of the active domain of $D$; since the schema is fixed, $\lvert D \rvert \le c \, n^{a}$ for constants $c$ and $a$ (the maximal arity).

1. If $Q$ is inversion-free, then for every database $D$ the lineage $\Phi_Q^D$ has an OBDD of size polynomial in $\lvert D \rvert$, computable in polynomial time. If $Q$ has an inversion, there is a constant $\gamma > 0$ and databases $D_n$ with active domains of size $n$ on which every OBDD for $\Phi_Q^{D_n}$ has size at least $2^{\gamma n}$ (which is exponential in a power of $\lvert D_n \rvert$, not necessarily in $\lvert D_n \rvert$ itself).
2. There is a safe UCQ $Q_W$, whose probability on tuple-independent databases is computable in polynomial time by lifted inference with inclusion–exclusion, and databases $D_n$ with active domains of size $n$, such that every FBDD and every decision-DNNF representing $\Phi_{Q_W}^{D_n}$ has size $2^{n^{\Omega(1)}}$, in particular not bounded by any polynomial in $\lvert D_n \rvert$.

## Expansion

Normalization matters: appending a redundant disjunct can introduce syntactic inversions without changing any lineage, so the criterion is applied to the minimized query. For inversion-free queries, a uniform order of the attributes of each relation, compatible with the hierarchy of variables in all disjuncts, lets one build the lineage by scanning the domain values in a fixed global order, which gives an OBDD of polynomial width and size. When an inversion exists, databases containing all tuples over a domain of size $n$ force any variable order to read tuples in conflicting orders for many pairs of values, and a fooling-set argument gives OBDD size exponential in $n$. Item 2 contrasts lifted inference, which computes the probability of $Q_W$ with inclusion–exclusion and cancellations, with a lower bound for FBDDs and decision-DNNFs proved by a combinatorial covering argument on the lineage, parametrized by the domain size.

Key unstated prerequisites needed before this node is ready for formalization:

- Lineage of a fixed UCQ on a database and the representation languages OBDD, FBDD and decision-DNNF.
- Minimization of UCQs, inversions, and the construction of polynomial OBDDs for inversion-free queries.
- Lower-bound techniques for OBDDs, FBDDs and decision-DNNFs, and lifted inference with inclusion–exclusion.

## Depends on

- [Hierarchical conjunctive queries](../hierarchical-conjunctive-queries.md)
- [Tuple-independent probabilistic databases and query probability](../tuple-independent-probabilistic-databases.md)

## Proof depends on

- [Dichotomy for unions of conjunctive queries on tuple-independent probabilistic databases](../dichotomy-for-ucqs-on-probabilistic-databases.md)
- [Hierarchical conjunctive queries](../hierarchical-conjunctive-queries.md)
- [Tuple-independent probabilistic databases and query probability](../tuple-independent-probabilistic-databases.md)

## Sources

- A. Jha and D. Suciu, "Knowledge compilation meets database theory: compiling queries to decision diagrams", Theory of Computing Systems 52(3) (2013), pp. 403–440, [doi:10.1007/s00224-012-9392-5](https://doi.org/10.1007/s00224-012-9392-5) (the OBDD characterization of inversion-free unions of conjunctive queries).
- P. Beame, J. Li, S. Roy and D. Suciu, "Exact model counting of query expressions: limitations of propositional methods", ACM Transactions on Database Systems 42(1) (2017), Article 1, [doi:10.1145/2984632](https://doi.org/10.1145/2984632) (lower bounds for FBDDs and decision-DNNFs on lineages of a query tractable by lifted inference).
