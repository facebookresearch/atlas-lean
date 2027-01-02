# Fleming–Viot martingale-problem solutions satisfy the moment hierarchy

Let $E$ be a compact metric space and $B$ a bounded jump-type mutation operator on $C(E)$. For $n \ge 1$ and $f \in C(E^n)$ put $\Phi_f(\mu) = \langle f, \mu^{\otimes n} \rangle$, let $B^{(n)} = \sum_{i=1}^n B_i$ with $B_i$ acting in coordinate $i$, and for $i < j$ let $\Phi_{ij} : C(E^n) \to C(E^{n-1})$ identify coordinates $i$ and $j$. Suppose $X$ solves the Fleming–Viot martingale problem on $\mathcal M_1(E)$ for the generator

$$A \Phi_f = \Phi_{B^{(n)} f} + \sum_{1 \le i < j \le n} \bigl(\Phi_{\Phi_{ij} f} - \Phi_f\bigr)$$

on all such test functions. Since $A \Phi_f$ is bounded and continuous, the compensated processes are true martingales, and taking expectations shows that $m_n(t)(f) = \mathbb E \langle f, X_t^{\otimes n} \rangle$ satisfies the integral system of the [Fleming–Viot moment hierarchy](fleming-viot-moment-hierarchy-triangular-bounded.md),

$$m_n(t)(f) = m_n(0)(f) + \int_0^t \Bigl[m_n(s)(L_n f) + \sum_{i<j} m_{n-1}(s)(\Phi_{ij} f)\Bigr] ds, \qquad L_n = B^{(n)} - \tbinom n2 I,$$

with $m_n(0)(f) = \mathbb E \langle f, X_0^{\otimes n} \rangle$. For $n = 1$, $\mathbb E \langle f, X_t \rangle = \mathbb E \langle e^{tB} f, X_0 \rangle$.

## Depends on

- [Fleming-Viot moment hierarchy: triangular bounded Volterra system and unique solvability](fleming-viot-moment-hierarchy-triangular-bounded.md)
- [Martingale problems (generic definition)](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Martingales indexed by a preordered set](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Probability measures on a separable space form a metrizable space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-space-are-metrizable.md)
- [Bounded-rate jump Markov process on a compact space by uniformization](../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/bounded-rate-jump-markov-process-on-a-compact-sp.md)
- [Exponential of a bounded operator](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/exponential-of-a-bounded-operator-is-a-uniformly-continuous-group.md)

## Proof depends on

- [Continuous maps on a compact space are bounded](../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Pointwise limits of measurable functions are measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Integrability of bounded test functions](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integrable-of-bounded.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Finite-type Fleming–Viot and Wright–Fisher martingale problems](finite-type-fleming-viot-k-allele-wright-fisher.md)
- [The K-allele generator with parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)

## Sources

- D. A. Dawson, "Measure-valued Markov processes", in *École d'Été de Probabilités de Saint-Flour XXI–1991*, Lecture Notes in Mathematics 1541, Springer, 1993, duality for Fleming–Viot, <https://link.springer.com/chapter/10.1007/BFb0084190>
