# Policy iteration for template polyhedra and complexity barriers

Strategy and policy iteration compute sound fixed points—and, via upward max-strategy iteration, exact least fixed points—over rational and integer template-linear-constraint domains, while worst-case iteration counts face exponential lower bounds for standard memoryless improvement rules.

Let $T \in \mathbb{Q}^{m \times n}$ be a fixed matrix of linear template rows, and define the template polyhedron domain $\mathcal{T}_T = \{\bot\} \cup (\mathbb{R} \cup \{+\infty\})^m$ with concretization $\gamma(\bot) = \emptyset$ and $\gamma(c) = \{x \in \mathbb{R}^n \mid T x \le c\}$ (identifying infeasible bound vectors $c$ with $\bot$ upon canonicalization). Over monotone systems of affine assignments, linear guards, and joins in $\mathcal{T}_T$, linear-programming duality encodes abstract transfer functions as min–max–plus (or rational affine) equation systems, enabling widening-free downward policy iteration and exact upward max-strategy iteration over $\mathbb{R}$ and $\mathbb{Z}$, while deterministic all-switches strategy improvement admits exponential lower bounds via parity-game reductions.

## Expansion

A complete expansion splits this frontier umbrella into:

1. **Template linear-constraint domain and LP-duality policy representation** (Sankaranarayanan–Sipma–Manna 2005; Gaubert–Goubault–Taly–Zennou 2007): concretization of $T x \le c$, Farkas-dual encoding of affine transformers as pointwise minima over dual feasible multipliers, and soundness of policy evaluation.
2. **Exactness of max-strategy iteration for rational and integer systems** (Gawlitza–Seidl 2011): reduction of nested min/max affine systems to finite sequences of linear or integer-linear optimization subproblems, including feasibility certificates.
3. **Degeneracy and anti-cycling rules** (Gaubert et al. 2007; Gawlitza–Seidl 2011): ensuring strict progress and termination in the presence of zero-weight cycles or degenerate LP bases.
4. **Exponential lower bounds for memoryless strategy improvement** (Friedmann 2009): binary-counter parity-game families on which the standard Vöge–Jurdziński all-switches strategy-improvement rule performs exponentially many iterations.

## Depends on

- [Soundness, termination, and exactness of policy iteration](soundness-and-exactness-of-policy-iteration.md)
- [Convex polyhedra abstract domain and double description](../numerical-abstract-domains/convex-polyhedra-double-description-domain.md)

## Proof depends on

- [Soundness, termination, and exactness of policy iteration](soundness-and-exactness-of-policy-iteration.md)
- [Strong closure is a normal form for octagons](../../static-analysis/sound-optimal-and-complete-abstractions/strong-closure-is-a-normal-form-for-octagons.md)

## Sources

- S. Gaubert, E. Goubault, A. Taly, and S. Zennou, "Static analysis by policy iteration on relational domains", *ESOP 2007*, LNCS 4421, Springer, 2007, pp. 237–252, <https://doi.org/10.1007/978-3-540-71316-6_17>
- T. Gawlitza and H. Seidl, "Solving systems of rational equations through strategy iteration", *ACM Transactions on Programming Languages and Systems* 33(3):11, 2011, <https://doi.org/10.1145/1961204.1961207>
- O. Friedmann, "An exponential lower bound for the parity game strategy improvement algorithm as we know it", *Proceedings of the 24th Annual IEEE Symposium on Logic in Computer Science (LICS 2009)*, 2009, pp. 145–156, <https://doi.org/10.1109/LICS.2009.27>
