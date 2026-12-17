# Ieong–Shoham: marginal contribution nets

For coalitional games given by marginal contribution nets with rational rule values, the Shapley value is a sum of explicit per-rule terms computable in linear time, deciding core membership of a payoff vector is coNP-complete, and deciding core nonemptiness is coNP-hard.

**Theorem (Ieong and Shoham, 2005).** A *marginal contribution net* over a finite set $N$ of agents is a finite list of rules $\varphi \to v$, where $v \in \mathbb Q$ is written in binary and the pattern $\varphi$ is a conjunction $p_1 \wedge \dots \wedge p_a \wedge \neg n_1 \wedge \dots \wedge \neg n_b$ of $a \ge 1$ positive literals and $b \ge 0$ negative literals over distinct agents. A coalition $S \subseteq N$ satisfies $\varphi$ if $p_1, \dots, p_a \in S$ and $n_1, \dots, n_b \notin S$, and the net represents the transferable-utility game $u(S) = \sum \{ v : (\varphi \to v) \text{ a rule satisfied by } S \}$; since every pattern has a positive literal, $u(\emptyset) = 0$. The size of the net is the total length of its patterns and values. Then:

- (i) the Shapley value of an agent is the sum over rules of its Shapley value in the game defined by that rule alone; in a rule $\varphi \to v$ with $a$ positive and $b$ negative literals, each positive literal agent receives $\frac{(a - 1)!\, b!}{(a + b)!}\, v$, each negative literal agent receives $-\frac{a!\, (b - 1)!}{(a + b)!}\, v$ (when $b \ge 1$), and every other agent receives $0$; for $b = 0$ this is $v / a$ for each agent of the rule. Hence the Shapley value of every agent is computable with a number of arithmetic operations linear in the size of the net, and in polynomial time;
- (ii) *core membership*, deciding, given a net and a payoff vector $x \in \mathbb Q^N$, whether $x(N) = u(N)$ and $x(S) \ge u(S)$ for all $S \subseteq N$, where $x(S) = \sum_{i \in S} x_i$, is $\mathrm{coNP}$-complete;
- (iii) *core nonemptiness*, deciding, given a net, whether its game has a nonempty core, is $\mathrm{coNP}$-hard.

## Expansion

For (i), the Shapley value is additive over games, and the game of one rule is symmetric among its positive literals and among its negative literals; a positive literal agent is pivotal for the rule exactly in the orderings where it comes after all other positive literals and before all negative ones, and a negative literal agent cancels the rule exactly when all positive literals precede all negative ones and it is the first negative literal. The source also allows patterns made only of negative literals, which the empty coalition satisfies, so that $u(\emptyset)$ may be nonzero; they are excluded here so that $u(\emptyset) = 0$, the convention under which the Shapley value is defined. The values of a rule with $b \ge 1$ sum to $0$, as such a rule does not apply to the grand coalition. For (ii), a coalition $S$ with $u(S) > x(S)$, or a failure of $x(N) = u(N)$, is a polynomial-size certificate of nonmembership, so the problem is in $\mathrm{coNP}$. Hardness for (ii) and (iii) transfers from Deng and Papadimitriou's graph games: a graph with rational edge weights $w_{ij}$ is encoded in the same space by the rules $i \wedge j \to w_{ij}$, and for graph games core membership is $\mathrm{coNP}$-complete, while core nonemptiness is $\mathrm{coNP}$-complete because the core is nonempty exactly when the graph has no negative cut. Membership of (iii) in $\mathrm{coNP}$ is left open by the source: unlike graph games, a net may have an empty core although no hypercut has negative weight.

Key unstated prerequisites needed before this node is ready for formalization:

- The Shapley value of a transferable-utility game with $u(\emptyset) = 0$, its additivity and symmetry axioms, and the orderings formula.
- The core of a transferable-utility game and its description by coalition inequalities.
- Deng and Papadimitriou's $\mathrm{coNP}$-completeness of core membership and core nonemptiness for graph games, with the latter through the $\mathrm{NP}$-completeness of deciding whether a negative cut exists.
- Bit-length bounds for rational arithmetic on the factorial ratios in (i).

## Depends on

- [Solution concepts of graph games (Deng-Papadimitriou)](../solution-concepts-of-graph-games.md)
- [Core allocation](../bondareva-shapley-theorem/is-core-allocation.md)

## Proof depends on

- [Solution concepts of graph games (Deng-Papadimitriou)](../solution-concepts-of-graph-games.md)
- [Core allocation](../bondareva-shapley-theorem/is-core-allocation.md)

## Sources

- Samuel Ieong and Yoav Shoham, "Marginal contribution nets: a compact representation scheme for coalitional games", *Proceedings of the 6th ACM Conference on Electronic Commerce (EC 2005)*, 2005, 193–202, [https://doi.org/10.1145/1064009.1064030](https://doi.org/10.1145/1064009.1064030) (Section 3 for rules with positive and negative literals and the convention for patterns with only negative literals; Proposition 4 for graph games; Section 4 and Proposition 5 for the Shapley value and the per-rule formulas; Section 5.1, Proposition 6 for core membership and Proposition 7 for core nonemptiness).
