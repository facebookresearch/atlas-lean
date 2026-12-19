# Constant potential in a radial cavity

Let $U$ be the normalized Newtonian volume potential of a radial density $F$ in dimension $n\ge3$. If $R>0$ and the density vanishes at radii $s<R$, the potential is constant on the closed ball of radius $R$, with value

$$U(r)=-\frac{1}{n-2}\int_R^\infty s F(s)\,ds\qquad(0\le r\le R).$$

The gradient in the open cavity therefore vanishes; the constant potential need not itself be zero.

## Depends on

- [Newtonian volume potential of a radial source](newtonian-volume-potential-of-a-radial-source.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The Newtonian kernel is harmonic away from the origin](../harmonic-on-nhd-one-div-norm-pow-sub-two.md)
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): in polar coordinates at the center the Newtonian power times the volume factor leaves one power of the source radius.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): at a boundary observation point, truncate the volume source to radii larger than $R+\varepsilon$, then let $\varepsilon\downarrow0$; the absolute Newtonian integrand dominates the truncated ones.
- [Value of a radial Newtonian volume potential at the center](value-of-a-radial-newtonian-volume-potential-at-the-center.md)

## Expansion

The center-value lemma supplies the polar integration in (7.3.1), p. 258. To finish the expansion, justify harmonicity on the open source-free ball, use Theorem 7.2.4(i), (7.2.14), p. 256, to identify each interior spherical value with the center value, and justify passage to the boundary for the volume density in Theorem 7.3.1(ii), p. 259.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=268), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.3.1, (7.3.1), p. 258, Theorem 7.3.1(ii) and Remark 7.3.1, p. 259; §7.2.4, Theorem 7.2.4(i), (7.2.14), p. 256.
- Pinned Mathlib's [radial integral for additive Haar measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L297-L298) gives the radial volume factor; for Euclidean volume the constant is $n$ times the unit-ball volume, namely $\sigma_n$ (Ivrii, p. 255). This is a proof input, not the shell theorem.
