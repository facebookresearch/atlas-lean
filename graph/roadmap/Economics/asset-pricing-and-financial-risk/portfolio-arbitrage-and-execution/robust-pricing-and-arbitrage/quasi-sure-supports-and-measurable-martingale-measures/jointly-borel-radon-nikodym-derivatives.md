# Jointly Borel Radon–Nikodym derivatives

Let $\Omega$ and $\Omega_1$ be Polish spaces, give $\mathcal P(\Omega_1)$ the weak topology, and let

$$\mu, \mu' : \Omega \times \mathcal P(\Omega_1) \to \mathcal P(\Omega_1)$$

 be Borel. There is a Borel function

$$D : \Omega \times \Omega \times \mathcal P(\Omega_1) \times \mathcal P(\Omega_1) \times \Omega_1 \to \mathbb R$$

such that, for all $\omega, \omega' \in \Omega$ and $P, P' \in \mathcal P(\Omega_1)$, $D(\omega, \omega', P, P'; \cdot)$ is a version of the Radon–Nikodym derivative of the absolutely continuous part of $\mu(\omega, P)$ with respect to $\mu'(\omega', P')$ on the Borel σ-field of $\Omega_1$.

## Depends on

- [Probability measures on a Polish space form a Polish space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Joint measurability of the kernel Radon–Nikodym derivative](../../../../../Probability/kernels/recovering-a-kernel-from-its-radon-nikodym-deriv/joint-measurability-of-the-kernel-radon-nikodym-derivative.md)
- [The kernel Radon–Nikodym derivative at a fixed input](../../../../../Probability/kernels/recovering-a-kernel-from-its-radon-nikodym-deriv/the-kernel-radon-nikodym-derivative-at-a-fixed-input.md)
- [The kernel Radon–Nikodym derivative is almost everywhere finite](../../../../../Probability/kernels/recovering-a-kernel-from-its-radon-nikodym-deriv/the-kernel-radon-nikodym-derivative-is-almost-everywhere-finite.md)
- [Polish spaces](../../../../../Topology/descriptive-set-theory/polish-spaces/polish-spaces.md)
- [The Borel σ-algebra of a second-countable space is countably generated](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/countably-generated-borel-sigma-algebra.md)
- [Borel σ-algebra of a countable product of second-countable spaces](../../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [The Borel σ-algebra of the space of probability measures](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md)
- [Borel measurability of a stochastic kernel from a generating class](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-measurability-of-stochastic-kernels.md)

## Expansion

A proof still needs, on its own page linked here, Doob's theorem in the form this statement uses: for finite kernels $\kappa, \eta$ from a measurable space $E$ to a measurable space $Y$ whose σ-algebra is countably generated, there is a real-valued function on $E \times Y$, measurable for the product σ-algebra, whose section at each $e \in E$ is a version of the Radon–Nikodym derivative of the absolutely continuous part of $\kappa(e)$ with respect to $\eta(e)$. Until it is in place, this page is not ready.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.2, Lemma 4.7 (PDF p. 22).
- Dellacherie and Meyer, *Probabilities and Potential B*, a result of Doob: Theorem V.58, p. 52, and the remark after it (not read; unverified).
