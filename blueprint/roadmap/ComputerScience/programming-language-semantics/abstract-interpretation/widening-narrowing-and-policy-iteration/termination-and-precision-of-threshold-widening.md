# Termination and precision of threshold widening

For every finite threshold set, threshold widening on finite-dimensional interval boxes is a valid widening operator with an explicit step bound and is pointwise at least as precise as standard interval widening.

Let $V$ be a finite set of variables, let $T \subset \mathbb{Z}$ (or $T \subset \mathbb{Q}$) be a finite set of thresholds with cardinality $|T|$, and let $\nabla_T$ be the [threshold widening operator](threshold-widening-operator.md) on $\mathcal{I}^V$, with $\nabla = \nabla_\emptyset$ denoting standard interval widening. Then:

1. **Upper bound property.** For all $X, Y \in \mathcal{I}^V$, $X \sqcup Y \sqsubseteq X \mathbin{\nabla_T} Y$.
2. **Finite stabilization with explicit bound.** For every sequence $(Y_n)_{n \in \mathbb{N}}$ in $\mathcal{I}^V$, the ascending sequence $X_0 = Y_0$, $X_{n+1} = X_n \mathbin{\nabla_T} Y_{n+1}$ is increasing and makes at most $1 + 2|V|(|T| + 1)$ strict steps (at most $1$ step from $\bot_V$ to a nonempty box, and thereafter for each of the $2|V|$ endpoints at most $|T| + 1$ strict moves into $T \cup \{\pm\infty\}$). Hence $\nabla_T$ is a [widening operator](../../static-analysis/widening-and-narrowing/operators.md).
3. **Precision refinement.** For all $X, Y \in \mathcal{I}^V$,

$$
X \mathbin{\nabla_T} Y \sqsubseteq X \mathbin{\nabla} Y.
$$

If $T$ is infinite (for instance $T = \mathbb{Z}$), finite stabilization fails because $\nabla_{\mathbb{Z}}$ reduces to the join $\sqcup$ on increasing chains.

## Depends on

- [Threshold widening operator on intervals](threshold-widening-operator.md)
- [Widening and narrowing operators on a partial order](../../static-analysis/widening-and-narrowing/operators.md)

## Proof depends on

- [Threshold widening operator on intervals](threshold-widening-operator.md)
- [Guarded widening iteration reaches a sound bound](../../static-analysis/widening-and-narrowing/upward.md)

## Sources

- B. Blanchet, P. Cousot, R. Cousot, J. Feret, L. Mauborgne, A. Miné, D. Monniaux, and X. Rival, "A static analyzer for large safety-critical software", *PLDI 2003*, pp. 196–207, Section 7.1.2, <https://doi.org/10.1145/781131.781153>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.2.5, <https://doi.org/10.1561/2500000034>
