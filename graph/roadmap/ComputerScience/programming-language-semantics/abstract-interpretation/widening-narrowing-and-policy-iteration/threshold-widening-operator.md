# Threshold widening operator on intervals

Threshold widening refines standard interval widening by jumping unstable endpoints to the nearest threshold in a fixed finite set before extrapolating to infinity.

Let $\mathcal{I}(\mathbb{Z})$ be the [integer interval abstract domain](../numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md) (the same definition applies over $\mathbb{Q}$), and let $T \subset \mathbb{Z}$ be a finite set of thresholds. Define the *threshold widening operator* $\nabla_T : \mathcal{I}(\mathbb{Z}) \times \mathcal{I}(\mathbb{Z}) \to \mathcal{I}(\mathbb{Z})$ by $\bot \mathbin{\nabla_T} I = I$, $I \mathbin{\nabla_T} \bot = I$, and for nonempty intervals $[a, b], [c, d] \in \mathcal{I}(\mathbb{Z})$,

$$
[a, b] \mathbin{\nabla_T} [c, d] = \bigl[\ell_T(a, c),\, u_T(b, d)\bigr],
$$

where

$$
\ell_T(a, c) = \begin{cases}
a & \text{if } c \ge a, \\
\max\bigl(\{t \in T \mid t \le c\} \cup \{-\infty\}\bigr) & \text{if } c < a,
\end{cases}
$$

and

$$
u_T(b, d) = \begin{cases}
b & \text{if } d \le b, \\
\min\bigl(\{t \in T \mid t \ge d\} \cup \{+\infty\}\bigr) & \text{if } d > b.
\end{cases}
$$

When $T = \emptyset$, $\nabla_\emptyset$ coincides with the standard interval widening $\nabla$ that sends every unstable endpoint immediately to $\pm\infty$. On the box domain $\mathcal{I}(\mathbb{Z})^V$ over a finite set of variables $V$, $\nabla_T$ is applied componentwise (with $\bot \mathbin{\nabla_T} X = X$ and $X \mathbin{\nabla_T} \bot = X$).

## Depends on

- [Interval abstract domain and Galois insertion](../numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md)
- [Widening and narrowing operators on a partial order](../../static-analysis/widening-and-narrowing/operators.md)

## Proof depends on

- [Interval abstract domain and Galois insertion](../numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md)

## Sources

- B. Blanchet, P. Cousot, R. Cousot, J. Feret, L. Mauborgne, A. Miné, D. Monniaux, and X. Rival, "A static analyzer for large safety-critical software", *PLDI 2003*, pp. 196–207, Section 7.1.2, <https://doi.org/10.1145/781131.781153>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.2.5, <https://doi.org/10.1561/2500000034>
