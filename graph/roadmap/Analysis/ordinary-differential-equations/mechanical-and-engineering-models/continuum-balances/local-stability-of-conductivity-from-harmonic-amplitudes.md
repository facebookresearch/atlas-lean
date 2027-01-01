# Local stability of conductivity from harmonic amplitudes

Let $L>0$ and $\omega>0$ be known. On $[0,L]$ consider $c(x)T_t=(p(x)T_x)_x$ with smooth strictly positive conductivity $p$ and heat capacity $c$, both independent of time and temperature. Drive the left end with $T(t,0)=\cos(\omega t)$ and insulate the right end, $p(L)T_x(t,L)=0$. Measure the amplitude $r(x)=|U(x)|$ of the harmonic response $T(t,x)=\operatorname{Re}(e^{i\omega t}U(x))$ at every position, but not its phase. This is the periodic response, not a temperature snapshot during a transient.

All derivatives at an endpoint are one-sided. For fixed $c$, the reconstruction of $p$ is locally Lipschitz from admissible profiles in $C^4[0,L]$ to $C[0,L]$. Use $\|g\|_{C^k}=\max_{0\le j\le k}\sup_{[0,L]}|g^{(j)}|$. At each admissible profile there are a neighborhood in this relative topology and a finite $K$ such that any two profiles there satisfy $\|p_1-p_2\|_\infty\le K\|r_1-r_2\|_{C^4}$.

## Depends on

- [Fick's first law](../../../partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-flux.md): only for the sign convention of the conductive flux, $-pT_x$ here; the balance used is the variable-coefficient one stated above.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Range of harmonic temperature amplitudes](range-of-harmonic-temperature-amplitudes.md)
- [Conductivity from one harmonic temperature amplitude](conductivity-from-one-harmonic-temperature-amplitude.md)

## Proof depends on

- [Taylor expansion from one endpoint of a segment to the other](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-expansion-with-integral-remainder-along-a/taylor-expansion-from-one-endpoint-of-a-segment.md): use the one-sided formula at the insulated end, by a limit from interior segments.
- [Minimum of a continuous function on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- Norm bound for interval integrals (Mathlib, `intervalIntegral.norm_integral_le_integral_norm`).

## Expansion

Check the heat balance and flux sign against the cited example. Use the fixed-interval formulas for $A,B,D$ in the range argument. Taylor's formula bounds the change of $A$ by one sixth of the uniform change of the fourth derivative. Keep the denominators and the argument of the square root uniformly positive in a neighborhood.

## Sources

For the heat equation only: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), pp. 18–19. The result is derived here.

- Mathlib, [norm bound for interval integrals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L754-L756).
