# Gottlob-Lee-Valiant-Valiant: size bounds for conjunctive queries with functional dependencies

A coloring number of the query variables gives tight worst-case bounds on the output size of conjunctive queries without functional dependencies and with simple functional dependencies, while for compound functional dependencies entropy methods give upper and lower bounds that need not meet.

**Theorem (Gottlob, Lee, Valiant and Valiant, 2012).** Let $Q(\bar u) \leftarrow R_1(\bar x_1), \dots, R_m(\bar x_m)$ be a conjunctive query with $m \ge 1$ atoms (self-joins allowed), output variables $\bar u$ and possibly existential variables, and let $\Sigma$ be a set of functional dependencies on the relations. Each dependency of $\Sigma$ on a relation $R$ induces, for every atom $R(\bar x_i)$ of $Q$, the dependency among the corresponding variables; $Q$ is first chased with these dependencies, which identifies variables forced to be equal. A *coloring* assigns to each variable $v$ a finite set $L(v)$ of colors; it is *valid* if every induced dependency $X \to y$ satisfies $L(y) \subseteq \bigcup_{x \in X} L(x)$. For a valid coloring with $\max_i \lvert \bigcup_{v \in \bar x_i} L(v) \rvert \ge 1$ let its value be $\lvert \bigcup_{u \in \bar u} L(u) \rvert / \max_i \lvert \bigcup_{v \in \bar x_i} L(v) \rvert$, and let the *color number* $C(Q)$ be the maximum value over such colorings ($C(Q) = 0$ if $\bar u$ is empty, a Boolean query having at most one output tuple). Let $r_{\max}(D) = \max_i \lvert R_i^D \rvert$.

1. If $\Sigma$ is empty, or consists of simple functional dependencies (single-attribute left-hand sides, such as simple keys), then $\lvert Q(D) \rvert \le r_{\max}(D)^{C(Q)}$ for every database $D$ satisfying $\Sigma$, and this bound is tight: there are databases $D$ satisfying $\Sigma$ with arbitrarily large $r_{\max}(D)$ and $\lvert Q(D) \rvert = r_{\max}(D)^{C(Q)}$.
2. For arbitrary (compound) functional dependencies, the color number still yields a lower bound on the worst-case exponent and an entropy-based quantity yields an upper bound, and the two are not equal in general.

## Expansion

For the upper bound in item 1, if $Q(D)$ is empty there is nothing to prove; otherwise take the uniform distribution on $Q(D)$ and, for each output tuple, a fixed witness valuation of all variables of $Q$, which gives a distribution on valuations whose entropy on $\bar u$ is $\log \lvert Q(D) \rvert$; existential variables need this choice, because the uniform distribution on the output alone gives no entropy on them. Shearer-type inequalities for the atoms, together with the vanishing of the conditional entropy of a variable given the determining variable of a simple dependency, bound $\log \lvert Q(D) \rvert$ by $C(Q) \log r_{\max}(D)$, the color number being the value of the corresponding linear program and its dual. For tightness, take an optimal valid coloring with integral color sets, give each color a domain of size $M$, and let every relation be the product of the domains of the colors of its variables, so that $r_{\max} = M^{a}$ and $\lvert Q(D) \rvert = M^{b}$ with $b / a = C(Q)$; validity makes the simple dependencies hold. For compound dependencies, the entropy argument needs general Shannon inequalities, giving an upper bound that colorings do not always match.

Key unstated prerequisites needed before this node is ready for formalization:

- Valid colorings, the color number and its linear-programming formulation, after chasing the query with the functional dependencies.
- Entropy arguments for output-size upper bounds with witness valuations for existential variables, and product constructions for lower bounds.
- The chase of a conjunctive query with functional dependencies.

## Depends on

- [AGM output-size bound for join queries](../../join-processing/agm-output-size-bound-for-join-queries.md)
- [Entailment of functional dependencies](../../functional-dependencies/entails.md)

## Proof depends on

- [AGM output-size bound for join queries](../../join-processing/agm-output-size-bound-for-join-queries.md)
- [Entailment of functional dependencies](../../functional-dependencies/entails.md)

## Sources

- G. Gottlob, S. T. Lee, G. Valiant and P. Valiant, "Size and treewidth bounds for conjunctive queries", Journal of the ACM 59(3) (2012), Article 16, [doi:10.1145/2220357.2220363](https://doi.org/10.1145/2220357.2220363) (the coloring-number bounds without dependencies and with simple keys, the entropy-based bounds for compound dependencies and the treewidth-preservation characterization, stated in the abstract).
