# Interval abstract domain and Galois insertion

The integer (or real) interval abstract domain abstracts sets of numbers by closed extended intervals $[a, b]$ with bottom $\bot$, forming a complete lattice of infinite height related to the concrete powerset by a Galois insertion and lifting pointwise to non-relational variable boxes.

Let $\overline{\mathbb{Z}} = \mathbb{Z} \cup \{-\infty, +\infty\}$ with the standard total order $-\infty < n < +\infty$ for all $n \in \mathbb{Z}$. The *integer interval lattice* is

$$
\mathcal{I}(\mathbb{Z}) = \{\bot\} \cup \bigl\{[a, b] \mid a \in \mathbb{Z} \cup \{-\infty\},\; b \in \mathbb{Z} \cup \{+\infty\},\; a \le b\bigr\},
$$

ordered by $\bot \sqsubseteq I$ for all $I$ and $[a, b] \sqsubseteq [c, d] \iff c \le a \land b \le d$, with top element $\top = [-\infty, +\infty]$. On nonempty intervals, binary join and meet are

$$
[a, b] \sqcup [c, d] = [\min(a, c),\, \max(b, d)], \qquad
[a, b] \sqcap [c, d] = \begin{cases}
[\max(a, c),\, \min(b, d)] & \text{if } \max(a, c) \le \min(b, d), \\
\bot & \text{otherwise.}
\end{cases}
$$

Arbitrary suprema and infima exist in $\overline{\mathbb{Z}}$, making $\mathcal{I}(\mathbb{Z})$ a [complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md) of infinite ascending and descending height. The concretization and abstraction maps between $(\mathcal{P}(\mathbb{Z}), \subseteq)$ and $\mathcal{I}(\mathbb{Z})$ are $\gamma_{\mathcal{I}}(\bot) = \emptyset$, $\gamma_{\mathcal{I}}([a, b]) = \{z \in \mathbb{Z} \mid a \le z \le b\}$, $\alpha_{\mathcal{I}}(\emptyset) = \bot$, and $\alpha_{\mathcal{I}}(S) = [\inf S, \sup S]$ for $S \neq \emptyset$, forming a [Galois insertion](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md) ($\alpha_{\mathcal{I}} \circ \gamma_{\mathcal{I}} = \mathrm{id}$).

For a finite set of program variables $V$, the *non-relational box domain* $\mathcal{I}(\mathbb{Z})^V$ consists of $\bot_V$ together with all total maps $\rho : V \to \mathcal{I}(\mathbb{Z}) \setminus \{\bot\}$, with concretization $\gamma_V(\bot_V) = \emptyset$ and $\gamma_V(\rho) = \{\sigma : V \to \mathbb{Z} \mid \forall v \in V,\; \sigma(v) \in \gamma_{\mathcal{I}}(\rho(v))\}$. The real interval domain $\mathcal{I}(\mathbb{R})$ with endpoints in $\mathbb{R} \cup \{\pm\infty\}$ likewise forms a complete lattice and Galois insertion with $(\mathcal{P}(\mathbb{R}), \subseteq)$; by contrast, closed rational intervals $\mathcal{I}(\mathbb{Q})$ with endpoints in $\mathbb{Q} \cup \{\pm\infty\}$ do not form a complete lattice (for instance, $\{q \in \mathbb{Q} \mid q^2 < 2\}$ has no least enclosing rational interval) and use concretization-only soundness.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Proof depends on

- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Sources

- P. Cousot and R. Cousot, "Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints", *Proceedings of the 4th ACM POPL*, 1977, pp. 238–252, Section 7, <https://doi.org/10.1145/512950.512973>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.2, <https://doi.org/10.1561/2500000034>
