# Resonant periods of the linearized pendulum

On the real periodic spaces $X_T$ and $Y_T$ with $T>0$, the linear map $L_T:X_T\to Y_T$ given by $L_T v=v''+v$ is an isomorphism of Banach spaces if and only if

$$
T\notin\{2\pi n:n=1,2,\ldots\}.
$$

Here isomorphism means that the bounded linear map is bijective and has a bounded inverse. The excluded periods are precisely those at which the linearized problem resonates.

## Depends on

- [Periodic pendulum forcing map](periodic-pendulum-forcing-map.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Nonresonant forced oscillator](../../../ordinary-differential-equations/exists-unique-periodic-solution-and-is-b.md): this is the nonresonant direction after changing the period to $2\pi$; it does not assert the resonant obstruction.
- [Bounded inverse theorem](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-inverse-theorem.md)
- [For m, k > 0, A cos(ωt) solves the oscillator with energy k A² / 2](../../../../Physics/classical-mechanics/particles-and-oscillations/harmonic-oscillators-equilibrium-and-spring-netw/oscillator-explicit-solution.md): at $m=k=A=1$, cosine is a nonzero homogeneous solution.

## Expansion

Attach the rescaling to the fixed-period nonresonant oscillator and the completeness of the periodic spaces. Example 13.21, p. 398, states the criterion without that calculation; Examples 5.3–5.4, p. 92, give the norms and completeness on a compact interval.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §13.4, Example 13.21, p. 398](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=21), World Scientific (2001), for the linearisation and resonance at the positive integer multiples of $2\pi$. The exclusion here follows the resonance sentence: the existential qualifier attached to the printed inequality is a quantifier slip.
- Mathlib: [Periodicity of real cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L312 "Real.cos_periodic") and [natural multiples of a period](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Periodic.lean#L129 "Function.Periodic.nat_mul"): this same solution lies in the kernel for every excluded $T$.
