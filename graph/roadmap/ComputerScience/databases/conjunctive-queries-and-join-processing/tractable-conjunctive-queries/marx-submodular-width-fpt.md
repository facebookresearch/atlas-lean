# Marx's theorem: submodular width characterizes fixed-parameter tractable CSPs and conjunctive queries

For recursively enumerable classes $\mathcal{H}$ of hypergraphs (constraints of unbounded arity), bounded submodular width precisely characterizes when constraint satisfaction problems (equivalently, Boolean conjunctive query evaluation) are fixed-parameter tractable, assuming the Exponential Time Hypothesis (ETH).

**Theorem (Marx, 2010/2013).** Let $H = (V(H), E(H))$ be a finite hypergraph. A function $f : 2^{V(H)} \to \mathbb{R}_{\ge 0}$ is *edge-dominated* if $f(e) \le 1$ for every $e \in E(H)$, *monotone* if $f(X) \le f(Y)$ for $X \subseteq Y$, and *submodular* if $f(X) + f(Y) \ge f(X \cup Y) + f(X \cap Y)$ for all $X, Y \subseteq V(H)$; let $\mathcal{F}(H)$ be the set of all monotone, submodular, edge-dominated functions with $f(\emptyset) = 0$. The *submodular width* of $H$ is

$$
\mathrm{subw}(H) = \sup_{f \in \mathcal{F}(H)} \min_{(T, \{B_t\})} \max_{t \in V(T)} f(B_t),
$$

where the minimum ranges over all tree decompositions $(T, \{B_t\})$ of $H$. Let $\mathcal{H}$ be a recursively enumerable class of hypergraphs, and let $\mathrm{CSP}(\mathcal{H})$ be the Constraint Satisfaction Problem with constraints of arbitrary arity (equivalently, Boolean conjunctive query evaluation) restricted to instances whose constraint hypergraph $H$ lies in $\mathcal{H}$.

1. (**FPT upper bound**) If $\mathcal{H}$ has bounded submodular width ($\sup_{H \in \mathcal{H}} \mathrm{subw}(H) \le c$ for a constant $c$), then $\mathrm{CSP}(\mathcal{H})$ is fixed-parameter tractable parameterized by $|H|$ (solvable in time $g(|H|) \cdot |D|^{O(c)}$ for a computable function $g$, where $|D|$ is the instance / database size).
2. (**ETH lower bound**) Conversely, if $\mathcal{H}$ has unbounded submodular width, then assuming the Exponential Time Hypothesis (ETH), $\mathrm{CSP}(\mathcal{H})$ is not fixed-parameter tractable; in fact, no algorithm solves all instances with hypergraph $H \in \mathcal{H}$ and size $|D|$ in time $g(|H|) \cdot |D|^{o(\mathrm{subw}(H)^{1/4})}$.

In particular, submodular width strictly generalizes fractional hypertree width while characterizing the exact boundary of fixed-parameter tractability for arbitrary-arity conjunctive queries under ETH.

## Depends on

- [Constraint satisfaction instances and their hypergraphs](constraint-satisfaction-instances-and-their-hypergraphs.md)
- [Fixed-parameter tractable problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)
- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Proof depends on

- [Bounded fractional hypertree width makes constraint satisfaction polynomial](bounded-fractional-hypertree-width-makes-csp-polynomial.md)

## Expansion

Add a planned definition page for submodular width $\mathrm{subw}(H)$. Prove both directions of Marx (2013): (1) (**Upper bound**) Show that any instance whose hypergraph $H$ satisfies $\mathrm{subw}(H) \le c$ can be decomposed adaptively into a bounded number $f(|H|)$ of sub-instances, each admitting a tree decomposition whose bags have size at most $|D|^{O(c)}$ (using the minimax characterization of submodular width and Shearer's entropy inequality / fractional edge cover bounds from [bounded fractional hypertree width](bounded-fractional-hypertree-width-makes-csp-polynomial.md)), and solve each via Yannakakis-style dynamic programming; (2) (**ETH lower bound**) Prove that any hypergraph of large submodular width contains a large concurrent-flow / expander embedding of a hard 3-SAT / Partitioned Subgraph Isomorphism instance, yielding the $|D|^{\Omega(\mathrm{subw}(H)^{1/4})}$ lower bound under ETH.

## Sources

- D. Marx, "Tractable hypergraph properties for constraint satisfaction and conjunctive queries", *Journal of the ACM* 60(6) (2013), Article 42, Sections 1, 4–5 (conference version: *STOC 2010*, 735–744).
