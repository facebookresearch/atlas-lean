# Boolean and Cartesian predicate abstraction

Given a finite tuple of state predicates, Boolean predicate abstraction maps concrete state sets to exact Boolean combinations of predicates, while Cartesian predicate abstraction retains only conjunctions of predicate literals, each forming a Galois connection.

Let $\Sigma$ be a concrete state space and let $P = (p_1, \dots, p_k)$ be a finite tuple of predicates ($k \ge 1$, each $p_i \subseteq \Sigma$). Define the valuation map $v_P : \Sigma \to \{0, 1\}^k$ by $(v_P(s))_i = 1$ iff $s \in p_i$.

1. **Boolean predicate abstraction.** The *Boolean predicate domain* is the powerset lattice $\mathcal{B}(P) = (\mathcal{P}(\{0, 1\}^k), \subseteq)$ (identified with propositional formulas over $P$ modulo logical equivalence). Its abstraction and concretization maps are

$$
\alpha_{\mathcal{B}}(S) = \{v_P(s) \mid s \in S\}, \qquad \gamma_{\mathcal{B}}(B) = \{s \in \Sigma \mid v_P(s) \in B\},
$$

forming a [Galois connection](../../../programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md) between $(\mathcal{P}(\Sigma), \subseteq)$ and $\mathcal{B}(P)$ (and a Galois insertion when restricted to subsets of the realized image $v_P(\Sigma)$, inducing the [existential abstraction](../../safety-verification/existential-abstraction-preserves-actl.md) quotiented by $v_P$).

2. **Cartesian predicate abstraction.** Let $L_3 = \{0, 1, *\}$ ordered by $0 < *$ and $1 < *$ with $0, 1$ incomparable, and define the *Cartesian predicate domain* $\mathcal{C}(P) = \{\bot\} \cup L_3^k$ ordered componentwise with $\bot$ least. Its concretization is $\gamma_{\mathcal{C}}(\bot) = \emptyset$ and

$$
\gamma_{\mathcal{C}}(c) = \bigl\{s \in \Sigma \mid \forall i \in \{1, \dots, k\},\; (c_i = 1 \implies s \in p_i) \land (c_i = 0 \implies s \notin p_i)\bigr\},
$$

with best abstraction $\alpha_{\mathcal{C}}(\emptyset) = \bot$ and, for $S \neq \emptyset$,

$$
(\alpha_{\mathcal{C}}(S))_i = \begin{cases}
1 & \text{if } S \subseteq p_i, \\
0 & \text{if } S \cap p_i = \emptyset, \\
* & \text{otherwise.}
\end{cases}
$$

Together, $(\alpha_{\mathcal{C}}, \gamma_{\mathcal{C}})$ define the Cartesian Galois connection between $(\mathcal{P}(\Sigma), \subseteq)$ and $\mathcal{C}(P)$ (which is a Galois insertion when every nonempty cube $c \in L_3^k$ is inhabited, e.g., when $v_P$ is surjective).

## Depends on

- [Sound, optimal and complete abstractions](../../../programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)
- [Existential abstraction preserves ACTL*](../../safety-verification/existential-abstraction-preserves-actl.md)

## Proof depends on

- [Sound, optimal and complete abstractions](../../../programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Sources

- S. Graf and H. Saïdi, "Construction of abstract state graphs with PVS", *CAV 1997*, LNCS 1254, Springer, 1997, pp. 72–83, Section 2, <https://doi.org/10.1007/3-540-63166-6_10>
- T. Ball, A. Podelski, and S. K. Rajamani, "Boolean and Cartesian abstraction for model checking C programs", *TACAS 2001*, LNCS 2031, Springer, 2001, pp. 268–283, Section 3, <https://doi.org/10.1007/3-540-45319-9_19>
