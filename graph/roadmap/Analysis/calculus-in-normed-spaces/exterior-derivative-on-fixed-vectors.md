# Evaluating an exterior derivative on fixed vectors

Let $E$ and $F$ be normed spaces over a nontrivially normed field $K$. Let $\omega$ assign to each point of $E$ a continuous alternating $n$-linear map from $E$ to $F$. Suppose $\omega$ is differentiable within $S\subseteq E$ at $x$, that $x$ belongs to the closure of $S$, and that the tangent cone of $S$ at $x$ has dense $K$-linear span in $E$. These last two conditions ensure uniqueness of the derivative within the set. For any $v_0,\ldots,v_n\in E$,

$$
(d_S\omega)_x(v_0,\ldots,v_n)=
\sum_{i=0}^n(-1)^i D_S\big[y\mapsto
\omega_y(v_0,\ldots,\widehat v_i,\ldots,v_n)\big](x)\,v_i .
$$

Here $D_S$ is the Fréchet derivative within the set. In each summand the remaining vectors are held fixed, in their original order; the omitted vector supplies the direction of differentiation. No factorial divides the sum.

## Sources

- [Mathlib, `extDerivWithin_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean#L192-L197).
- [Differential geometry roadmap, §6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2428-L2435), for the application to primitives.
