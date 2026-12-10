# Integral of a derivative on an ordered interval

Let $a\le b$ be real numbers, let $E$ be a complete real normed space, and let $f,g:\mathbb R\to E$. Suppose $f$ is continuous on $[a,b]$ and, for each $t\in(a,b)$, $f$ has ordinary derivative $g(t)$ at $t$. If $g$ is interval-integrable from $a$ to $b$ for Lebesgue measure, then

$$
\int_a^b g(t)\,dt=f(b)-f(a).
$$

At the endpoints the hypothesis on $f$ concerns only continuity relative to the interval. It imposes no endpoint continuity on $g$ and requires no endpoint derivative of $f$. This formula evaluates the integral of a known derivative. It does not differentiate an integral with respect to its upper limit.

## Sources

- [Mathlib, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1140-L1144).
- [Differential geometry roadmap, §6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2428-L2435), for the application to primitives.
