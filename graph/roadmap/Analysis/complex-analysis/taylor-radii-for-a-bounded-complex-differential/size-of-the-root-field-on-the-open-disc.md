# Size of the root field on the open disc

For $M,\delta>0$ and $m>1$, the root field $F_m$ is holomorphic for $|w|<\delta$, is independent of the complex time variable, and satisfies

$$\sup_{|w|<\delta}|F_m(w)|=M.$$

This is a supremum on the open disc: the base of the power has modulus less than one there and approaches one as $w$ tends to $\delta$ along the real interval.

## Depends on

- [A root field on the state disc](a-root-field-on-the-state-disc.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): holomorphy applies because $(1+w/\delta)/2$ stays in the right half-plane; for a real exponent the modulus depends only on its modulus.
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=124), AMS Graduate Studies in Mathematics 140, §4.1, printed p. 113, the observation immediately after the displayed root equation, identifying the bounds in (4.9) with the parameters of the example.
- The real-exponent modulus identity used in the bound is [`Complex.norm_cpow_real`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L330).
