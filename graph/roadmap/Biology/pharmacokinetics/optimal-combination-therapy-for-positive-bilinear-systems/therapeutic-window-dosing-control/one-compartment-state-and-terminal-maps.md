# State and terminal maps for square-integrable inputs

Fix $T,k,V>0$ and $C_0\ge 0$. Let $H=L^2([0,T];\mathbb R)$ for Lebesgue measure, with controls identified almost
everywhere and no sign restriction. For $u\in H$ let $C_u$ be the absolutely continuous
state with $C_u(0)=C_0$ and $C_u'=-kC_u+u/V$ almost everywhere.

This state exists uniquely. The map $u\mapsto C_u$ into $C([0,T];\mathbb R)$ with the
uniform norm and the terminal map $u\mapsto C_u(T)$ into $\mathbb R$ are affine. Both have
least Lipschitz constant

$$
L=\frac{1}{V}\sqrt{\frac{1-e^{-2kT}}{2k}}.
$$

In particular, for all $u,v\in H$,

$$
|C_u(T)-C_v(T)|\le\|C_u-C_v\|_\infty\le L\|u-v\|_2.
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Is Solution](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-solution-2.md)

## Proof depends on

- [Carathéodory solutions of linear systems with locally integrable inputs](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md)
- [Drug concentration under a supply schedule](../../one-compartment-linear-pharmacokinetics/drug-concentration.md), for the response with zero initial value.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md)
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Check the integrating factor calculation for representatives equal almost everywhere and
verify sharpness using the kernel at $T$.

## Sources

The sharp bounds for $L^2$ inputs are derived here.
E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer (1998), §8.3, (8.37)–(8.41), pp. 372–374, for background on tracking.
