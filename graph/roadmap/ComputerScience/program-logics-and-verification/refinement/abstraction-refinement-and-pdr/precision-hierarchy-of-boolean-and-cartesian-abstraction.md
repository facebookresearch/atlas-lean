# Precision and query-complexity hierarchy of Boolean and Cartesian abstraction

Boolean predicate abstraction strictly refines Cartesian predicate abstraction for $k \ge 2$ independent predicates by retaining disjunctive correlations across predicates, while Cartesian post-image computation issues $2k$ prover queries rather than enumerating $2^k$ Boolean minterms.

Let $\Sigma$ be a state space, let $P = (p_1, \dots, p_k)$ be a finite tuple of predicates ($k \ge 1$), and let $(\alpha_{\mathcal{B}}, \gamma_{\mathcal{B}})$ and $(\alpha_{\mathcal{C}}, \gamma_{\mathcal{C}})$ be [Boolean and Cartesian predicate abstraction](predicate-abstraction-boolean-and-cartesian.md). For any concrete transition relation $T \subseteq \Sigma \times \Sigma$ with post-image $\mathrm{post}_T(S) = \{s' \mid \exists s \in S,\; (s, s') \in T\}$, let $\mathrm{post}^\sharp_{\mathcal{B}} = \alpha_{\mathcal{B}} \circ \mathrm{post}_T \circ \gamma_{\mathcal{B}}$ and $\mathrm{post}^\sharp_{\mathcal{C}} = \alpha_{\mathcal{C}} \circ \mathrm{post}_T \circ \gamma_{\mathcal{C}}$ be their [optimal abstract transformers](../../../programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/the-optimal-abstraction-is-the-most-precise-sound.md). Then:

1. **Precision dominance.** For every $S \subseteq \Sigma$, $\gamma_{\mathcal{B}}(\alpha_{\mathcal{B}}(S)) \subseteq \gamma_{\mathcal{C}}(\alpha_{\mathcal{C}}(S))$, and for every $B \in \mathcal{B}(P)$,

$$
\gamma_{\mathcal{B}}\bigl(\mathrm{post}^\sharp_{\mathcal{B}}(B)\bigr) \subseteq \gamma_{\mathcal{C}}\bigl(\mathrm{post}^\sharp_{\mathcal{C}}(\alpha_{\mathcal{C}}(\gamma_{\mathcal{B}}(B)))\bigr).
$$

2. **Strictness witness for $k \ge 2$.** Suppose $k \ge 2$ and every truth valuation in $\{0, 1\}^k$ is realized by at least one state in $\Sigma$ (so $v_P : \Sigma \to \{0, 1\}^k$ is surjective). Take $S = \{s \in \Sigma \mid s \in p_1 \iff s \in p_2\}$. Every predicate $p_i$ ($1 \le i \le k$) is both true and false on $S$, so $\alpha_{\mathcal{C}}(S) = (*, \dots, *)$ and $\gamma_{\mathcal{C}}(\alpha_{\mathcal{C}}(S)) = \Sigma$, whereas $\gamma_{\mathcal{B}}(\alpha_{\mathcal{B}}(S)) = S \subsetneq \Sigma$.
3. **Theorem-prover query cost.** For a cube $c \in \mathcal{C}(P) \setminus \{\bot\}$, computing $\mathrm{post}^\sharp_{\mathcal{C}}(c)$ issues $2k$ implication queries (testing $\gamma_{\mathcal{C}}(c) \land T \models p'_i$ and $\gamma_{\mathcal{C}}(c) \land T \models \neg p'_i$ for $i = 1, \dots, k$), whereas explicit minterm enumeration for exact $\mathrm{post}^\sharp_{\mathcal{B}}$ over $\{0, 1\}^k$ issues $2^k$ satisfiability queries in the worst case.

## Depends on

- [Boolean and Cartesian predicate abstraction](predicate-abstraction-boolean-and-cartesian.md)
- [The optimal abstraction is the most precise sound one](../../../programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/the-optimal-abstraction-is-the-most-precise-sound.md)

## Proof depends on

- [Boolean and Cartesian predicate abstraction](predicate-abstraction-boolean-and-cartesian.md)
- [The optimal abstraction is the most precise sound one](../../../programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/the-optimal-abstraction-is-the-most-precise-sound.md)

## Sources

- T. Ball, A. Podelski, and S. K. Rajamani, "Boolean and Cartesian abstraction for model checking C programs", *TACAS 2001*, LNCS 2031, Springer, 2001, pp. 268–283, Section 3, <https://doi.org/10.1007/3-540-45319-9_19>
- T. Ball, R. Majumdar, T. Millstein, and S. K. Rajamani, "Automatic predicate abstraction of C programs", *PLDI 2001*, pp. 203–213, <https://doi.org/10.1145/378795.378846>
