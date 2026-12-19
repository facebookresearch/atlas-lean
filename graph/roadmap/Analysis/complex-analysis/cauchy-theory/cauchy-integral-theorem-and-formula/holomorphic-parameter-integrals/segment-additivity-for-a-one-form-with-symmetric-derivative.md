# Segment additivity for a one-form with symmetric derivative

Let $K$ be a real or complex scalar field (`RCLike`), and let $E,F$ be normed spaces over $K$ with their real normed space structures. Let $\omega$ assign to each point of $E$ a continuous $K$-linear map from $E$ to $F$. Let $S\subseteq E$ be convex over $\mathbb R$. At every $z\in S$ suppose $\omega$ has a real Fréchet derivative $D_z$ within $S$. Thus $D_z$ maps vectors in $E$ continuously and real-linearly to continuous $K$-linear maps $E\to F$. Suppose

$$
D_z(v)(w)=D_z(w)(v)\qquad(v,w\in T_z S).
$$

Here $T_z S$ is the real tangent cone: the limits of real multiples $r_i h_i$ along a nontrivial filter with $h_i\to0$ and $z+h_i\in S$ eventually. The multipliers need not be positive.

For any $a,b,c\in S$,

$$
\int_{[a,b]}\omega+\int_{[b,c]}\omega=\int_{[a,c]}\omega.
$$

Each integral is along the indicated straight segment from its first endpoint to its second, with the form applied to the velocity. The Bochner integral is zero for an incomplete target or a nonintegrable integrand.

## Sources

- [Mathlib, `Convex.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Poincare.lean#L290-L334); [real tangent directions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/TangentCone/Defs.lean#L47-L68); [curve integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean#L119-L139).
