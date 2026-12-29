# Time-inhomogeneous martingale problem

Let $E$ be a compact metric space with its Borel σ-algebra. Write $C(E)$ for the continuous real-valued functions on $E$ and $B(E)$ for the bounded Borel measurable real-valued functions on $E$. Let $(A_t)_{t \ge 0}$ be a family of linear operators $A_t : \mathcal D \to B(E)$ with common domain $\mathcal D \subseteq C(E)$. For every $f \in \mathcal D$ and finite $T \ge 0$, require $(s,x) \mapsto (A_s f)(x)$ to be jointly Borel measurable and bounded on $[0,T] \times E$.

On a filtered probability space $(\Omega, \mathcal F, (\mathcal F_t)_{t \ge 0}, \mathbb P)$, an $E$-valued process $X=(X_t)_{t \ge 0}$ is progressively measurable if, for every $T \ge 0$, the map $(s,\omega) \mapsto X_s(\omega)$ on $[0,T] \times \Omega$ is measurable for the product of the Borel σ-algebra on $[0,T]$ and $\mathcal F_T$. Such a process *solves the time-inhomogeneous martingale problem* for $(A_t)$ if, for every $f \in \mathcal D$, the process

$$M^f_t = f(X_t) - f(X_0) - \int_0^t (A_s f)(X_s)\, ds, \qquad t \ge 0,$$

is an $(\mathcal F_t)$-martingale. The integral is a pathwise Lebesgue integral.

For the constant family $A_t = A$ with $\mathcal D(A) = \mathcal D$, the joint measurability and boundedness condition is exactly $Af \in B(E)$ for each $f \in \mathcal D$. Fix a probability measure $\mu$ on $E$ and choose either continuous or càdlàg (right-continuous with left limits) paths. Among processes with paths in the chosen class, progressive measurability is equivalent to adaptedness, meaning that each $X_t$ is $\mathcal F_t$-measurable. In that class, $X$ solves the [generic martingale problem](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md) for $(A,\mu)$ if and only if $X_0$ has law $\mu$ and $X$ solves the time-inhomogeneous problem for the constant family with respect to the same filtration.

## Depends on

- [Martingale problems (generic definition)](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra from coordinate projections](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Measurability at the current time](../../../../Probability/stochastic-processes/adapted-processes/measurability-at-the-current-time.md)
- [Martingales indexed by a preordered set](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Continuous maps on a compact space are bounded](../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Composition of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Pointwise limits of measurable functions are measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Adapted time integral](../../../../Probability/stochastic-calculus/ordinary-integrals-of-progressive-processes/adapted-time-integral.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 4 (martingale problems; time-dependent generators via the space-time process), <https://doi.org/10.1002/9780470316658>
