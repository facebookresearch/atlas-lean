# Heap rules for nonempty bit lists

Let $Q$ be a fresh predicate symbol of arity four, and let $x,y,b_0,b_1$ be pairwise distinct formal variables. The two-field bit-list definition $\mathcal R_{\mathrm{list}}$ consists of the following two rules for each $a\in\{0,1\}$, where $b_a$ denotes the corresponding bit parameter:

$$
\begin{aligned}
Q(x,y,b_0,b_1)&\Leftarrow x\mapsto(b_a,y),\\
Q(x,y,b_0,b_1)&\Leftarrow x\mapsto(b_a,z)*Q(z,y,b_0,b_1).
\end{aligned}
$$

In each recursive rule, $z$ is fresh for the head and implicitly existential in the body. The distinctness of the formal variables does not impose any disequality on their values.

## Depends on

- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md)

## Proof depends on

None.

## Sources

- Mnacho Echenim, Radu Iosif and Nicolas Peltier, "Unifying Decidable Entailments in Separation Logic with Inductive Definitions", Automated Deduction – CADE 28 (2021), doi:10.1007/978-3-030-79876-5_11; arXiv:2012.14361v2, Section 3, proof of Theorem 6, pp. 6–7.
