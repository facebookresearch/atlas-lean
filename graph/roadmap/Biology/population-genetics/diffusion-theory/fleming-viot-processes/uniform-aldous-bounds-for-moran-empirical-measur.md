# Uniform Aldous bounds for Moran empirical-measure projections

Let $E$ be a compact metric space, $B f(x) = \int (f(y) - f(x))\, \kappa(x, dy)$ a bounded jump-type mutation generator with total rate at most $\lambda < \infty$, and $\mu^N$ the empirical measure of the [Moran system of $N$ particles](moran-particle-system-with-feller-mutation-on-a.md), in which each ordered pair resamples at rate $1/2$. For $f \in C(E)$,

$$\langle f, \mu^N_t \rangle = \langle f, \mu^N_0 \rangle + \int_0^t \langle Bf, \mu^N_s \rangle\, ds + M^{N,f}_t,$$

where $M^{N,f}$ is a càdlàg square-integrable martingale whose [predictable quadratic variation](../../../../Probability/martingales/stopping-times-and-martingale-problems/predictable-quadratic-variation-of-dynkin-martin.md) has a density $\Gamma_N(f)$ with

$$\Gamma_N(f) \le \frac{4 \lambda \|f\|^2}{N} + 2\|f\|^2:$$

the mutation of each of the $N$ particles contributes at most $\lambda (2\|f\|)^2 / N^2$, and resampling contributes $\sum_{i \ne j} \frac12 \bigl(f(x_i) - f(x_j)\bigr)^2 / N^2 \le 2\|f\|^2$. Hence for every bounded stopping time $\tau$ and $\delta > 0$,

$$\mathbb E\bigl|\langle f, \mu^N_{\tau + \delta} \rangle - \langle f, \mu^N_\tau \rangle\bigr|^2 \le 2\|Bf\|^2 \delta^2 + 2(4\lambda + 2)\|f\|^2 \delta,$$

uniformly in $N \ge 1$, and every jump of $\langle f, \mu^N \rangle$ has size at most $2\|f\|/N$. Applied to a countable dense family of $f \in C(E)$, with $\mathcal M_1(E)$ compact, these bounds verify the [Aldous tightness criterion](../../../../Probability/convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md). Since $\mathcal D(B) = C(E)$, no core is needed. The increment bound is essential: deterministic continuous paths such as $\sin(nt)$ have no jumps and are not tight.

## Depends on

- [Moran particle system with Feller mutation on a compact type space](moran-particle-system-with-feller-mutation-on-a.md)
- [Predictable quadratic variation of Dynkin martingales for bounded-generator jump processes](../../../../Probability/martingales/stopping-times-and-martingale-problems/predictable-quadratic-variation-of-dynkin-martin.md)
- [Aldous tightness criterion in D([0,T],E) with initial and compact-containment conditions](../../../../Probability/convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md)
- [Filtrations, stopping times and stopped values](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [The weak topology on the space of probability measures on a Polish space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)

## Proof depends on

- [Dynkin martingales of bounded-rate jump processes on compact metric spaces](../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/bounded-rate-jump-markov-process-on-a-compact-sp.md)
- [Optional stopping for right-continuous martingales at two bounded stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [A countable uniformly dense family in $C(E)$](../../../../MeasureTheory/measures/regular-measures/vague-limits-of-euclidean-radon-measures/countable-dense-tests-on-a-compact-metric-space.md)
- [Prokhorov's theorem on relative compactness of tight families of probability measures](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Expansion

- The semimartingale decomposition of $\langle f,\mu^N\rangle$ with drift $\langle Bf,\mu^N\rangle$ and the separate mutation and resampling contributions to $\Gamma_N(f)$.
- The uniform second-moment bound for increments of $\langle f,\mu^N\rangle$ at bounded stopping times, including increments truncated at the terminal time in Aldous's criterion.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, tightness via martingale decompositions, <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>
