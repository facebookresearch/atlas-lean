# Roth–Sönmez–Ünver: priority and egalitarian mechanisms for pairwise kidney exchange

In pairwise kidney exchange with 0–1 preferences over compatible kidneys, all Pareto-efficient matchings match equally many patients, priority mechanisms are efficient and make revealing all acceptable kidneys and all donors dominant, and an egalitarian lottery, equally incentive compatible, is Lorenz-dominant among feasible utility profiles.

**Theorem (Roth, Sönmez and Ünver, 2005).** Let $N=\{1,\dots,n\}$ be a finite set of patients, each with at least one willing but incompatible donor. Preferences are dichotomous: a patient is indifferent among all compatible kidneys and prefers any of them to having no live-donor transplant. Let $r_{ij}=1$ if $i\ne j$ and each of $i,j$ has a donor whose kidney the other accepts, $r_{ij}=0$ otherwise, and $K_i=\{j:r_{ij}=1\}$. A matching is a map $\mu:N\to N$ with $\mu(\mu(i))=i$ and $\mu(i)\in K_i\cup\{i\}$ for all $i$; $\mu(i)=j\ne i$ means that $i$ and $j$ exchange donor kidneys, and $\mu(i)=i$ means that $i$ receives no live-donor transplant. A patient's utility is $1$ if matched and $0$ otherwise; under a lottery over matchings it is her probability of being matched, and the feasible utility profiles are those induced by lotteries. A matching is Pareto efficient if no matching makes every patient weakly better off and some patient strictly better off.

1. The sets $J\subseteq N$ such that some matching matches every patient of $J$ are the independent sets of a matroid on $N$. A matching is Pareto efficient if and only if its set of matched patients is maximal under inclusion among matched sets; hence all Pareto-efficient matchings match the same number of patients.
2. For a priority order $1,\dots,n$ let $E^0$ be the set of all matchings and, for $k=1,\dots,n$, let $E^k=\{\mu\in E^{k-1}:\mu(k)\ne k\}$ if this set is nonempty and $E^k=E^{k-1}$ otherwise. A priority mechanism selects a matching in $E^n$; all of them match the same patients, and each is Pareto efficient.
3. Suppose that each patient $i$ reports a set $A_i\subseteq K_i$ of kidneys she declares acceptable (a kidney cannot be declared acceptable unless it is compatible) and reveals some of her donors, and that the mechanism uses the induced mutual-compatibility data. Under any priority mechanism, revealing her full set $K_i$ of acceptable kidneys and her full set of donors is a dominant strategy for each patient.
4. For a utility profile $u$ let $u_{(1)}\le\dots\le u_{(n)}$ be its entries in increasing order; $u$ Lorenz-dominates $v$ if $\sum_{s\le t}u_{(s)}\ge\sum_{s\le t}v_{(s)}$ for every $t$, with strict inequality for some $t$. There is a feasible utility profile $u^E$, constructed from the Gallai–Edmonds decomposition of the compatibility graph, that Lorenz-dominates every other feasible utility profile. An egalitarian mechanism, which selects a lottery with utility profile $u^E$, makes revealing the full set of acceptable kidneys and the full set of donors a dominant strategy for each patient, in terms of her probability of being matched.

## Expansion

Part 1: matched sets of a graph form the matching matroid, so the Pareto-efficient matchings, which are exactly those with inclusion-maximal matched sets because preferences are dichotomous, are the bases and have equal size. Part 2: the sets $E^k$ run the greedy algorithm on this matroid in priority order, so by the Rado–Edmonds theorem a priority matching maximizes any priority weighting of matched patients, and in particular it is Pareto efficient. Part 3 does not compare families of optimal matchings. Fix the others' reports and suppose patient $k$ is unmatched under the priority mechanism when she reports truthfully. If she instead declares some compatible kidneys unacceptable, every matching available under the new report is available under the truthful one, and the proof observes that $E^{k-1}$ computed from the new report is contained in $E^{k-1}$ computed from the truthful report; since $k$ is unmatched in every matching of the latter, she remains unmatched. Revealing an additional donor only enlarges a patient's set of mutually compatible patients, so donor revelation follows from the same argument. Part 4 uses the Gallai–Edmonds decomposition of the compatibility graph into underdemanded patients $N^U$, overdemanded patients $N^O$ and perfectly matched patients $N^P$; every Pareto-efficient matching matches all of $N^O\cup N^P$. For a set $J$ of odd components of the underdemanded part and a set $I$ of overdemanded patients, let $n_J$ be the number of patients in $J$, $C(J,I)$ the neighbours of $J$ in $I$, and $f(J,I)=(n_J-|J|+|C(J,I)|)/n_J$. The construction repeatedly removes the largest set of remaining components minimizing $f$ against the remaining overdemanded patients, together with their overdemanded neighbours; the minimizers are closed under union. Each patient of the removed components receives the minimum value of $f$, and every other patient receives $1$. Feasibility uses the equivalence of ex ante and ex post efficiency for lotteries over matchings, Lorenz dominance follows by comparing partial sums group by group, and incentive compatibility uses the effect on this construction of enlarging a patient's compatible set.

Key unstated prerequisites needed before this node is ready for formalization:

- the matching matroid of a finite graph and the Rado–Edmonds greedy characterization
- the Gallai–Edmonds structure theorem for maximum matchings
- lotteries over matchings, their allocation matrices and utility profiles, and the decomposition of an efficient allocation matrix into a lottery over efficient matchings
- the reporting model: declared acceptable sets are subsets of the truly compatible sets, and revealed donors are subsets of the available donors

## Depends on

- [Gallai-Edmonds structure theorem for maximum matchings](../../../GraphTheory/matchings-and-flows/gallai-edmonds-structure-and-blossoms/gallai-edmonds-structure-theorem.md)

## Proof depends on

- [Gallai-Edmonds structure theorem for maximum matchings](../../../GraphTheory/matchings-and-flows/gallai-edmonds-structure-and-blossoms/gallai-edmonds-structure-theorem.md)

## Sources

- Alvin E. Roth, Tayfun Sönmez and M. Utku Ünver, "Pairwise kidney exchange", Journal of Economic Theory 125(2), 2005, pp. 151–188, [https://doi.org/10.1016/j.jet.2005.04.004](https://doi.org/10.1016/j.jet.2005.04.004) (Section 3 with Proposition 1, Lemma 1 and Theorem 1; Section 4 with Lemma 2, Theorems 2–4 and the definition of Lorenz dominance).
