# Tracial von Neumann algebras and the 2-norm

Let $N$ be a von Neumann algebra on a complex Hilbert space, without a separability assumption. A **tracial von Neumann algebra** is a pair $(N,\tau)$ with a faithful normal tracial state $\tau:N\to\mathbb C$. This means that $\tau$ is complex-linear, takes nonnegative real values on positive operators and satisfies

$$
\tau(1)=1,\qquad \tau(xy)=\tau(yx),\qquad
\tau(x^*x)=0\ \Longrightarrow\ x=0
\quad (x,y\in N).
$$

Normality means that for every bounded increasing net of positive operators $a_i$ in $N$ with supremum $a$ in $N$, one has $\tau(a)=\sup_i\tau(a_i)$. The order is $a\le b$ when $b-a$ is positive. The **2-norm** associated to the trace is $\|x\|_{2,\tau}=\sqrt{\tau(x^*x)}$.

## Remarks

The [nonlocal games convention](../../../../../../QuantumInformation/quantum-foundations/undecidable-problems-for-nonlocal-games/entangled-constraint-satisfaction-games/tracial-von-neumann-algebras.md) fixes a separable Hilbert space $H$. Here we allow nonseparable spaces because a tracial ultraproduct can act by left multiplication on a nonseparable Hilbert space, its completion in the 2-norm. For separable $H$, a tracial state preserves the suprema above exactly when it is continuous in the weak operator topology on the operator-norm unit ball.

## Depends on

- [Concrete von Neumann algebra](../../../concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)
- [Linear map](../../../../../../Algebra/modules/linear-map.md)
- [Positive operator](../../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)
- [Least upper bound](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

None.

## Sources

- Kunnawalkam Elayavalli and Patchell, [Sequential commutation in tracial von Neumann algebras](https://doi.org/10.1016/j.jfa.2024.110719), Journal of Functional Analysis 288 (2025), 110719. Version read: [arXiv:2311.06392v4](https://arxiv.org/abs/2311.06392v4), Section 2.1, for tracial algebras and II$_1$ factors.
