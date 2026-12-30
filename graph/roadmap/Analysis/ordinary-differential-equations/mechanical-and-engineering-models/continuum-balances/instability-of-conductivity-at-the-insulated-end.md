# Instability of conductivity at the insulated end

Let $L>0$ and $\omega>0$ be known. On $[0,L]$ consider $c(x)T_t=(p(x)T_x)_x$ with smooth strictly positive conductivity $p$ and heat capacity $c$, both independent of time and temperature. Drive the left end with $T(t,0)=\cos(\omega t)$ and insulate the right end, $p(L)T_x(t,L)=0$. Measure the amplitude $r(x)=|U(x)|$ of the harmonic response $T(t,x)=\operatorname{Re}(e^{i\omega t}U(x))$ at every position, but not its phase. This is the periodic response, not a temperature snapshot during a transient.

All derivatives at an endpoint are one-sided. For fixed $c$, the reconstruction of $p$ need not even be continuous into the single value $p(L)$ in the $C^3$ topology, including at a constant medium. Use $\|g\|_{C^k}=\max_{0\le j\le k}\sup_{[0,L]}|g^{(j)}|$. In particular there are admissible profiles tending in $C^3$ to that of a constant medium, with the same constant heat capacity, for which the reconstructed endpoint conductivities do not tend to the original value.

## Depends on

- [Fick's first law](../../../partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-flux.md): only for the sign convention of the conductive flux, $-pT_x$ here; the balance used is the variable-coefficient one stated above.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Range of harmonic temperature amplitudes](range-of-harmonic-temperature-amplitudes.md)
- [Conductivity from one harmonic temperature amplitude](conductivity-from-one-harmonic-temperature-amplitude.md)

## Proof depends on

- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): a smooth cutoff for the instability example.
- [A cutoff that rises from zero to one](../../../calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md)
- Differentiating a primitive of a continuous function (Mathlib, `intervalIntegral.integral_hasDerivAt_right`).
- [Minimum of a continuous function on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Expansion

Check the heat balance and flux sign against the cited example. For $t=L-x$ increase $-r'(x)$ by $t^3\chi(t/\delta)$, where the smooth nonnegative cutoff equals one near zero and vanishes for arguments at least one. Integrate from the driven end. Compare the fourth derivatives at $L$ and the changes through order three.

## Sources

For the heat equation only: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), pp. 18–19. The result is derived here.

- Mathlib, [derivative of a primitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L728).
