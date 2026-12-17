# Lovász–Vempala O*(n^4) volume algorithm

Lovász and Vempala estimate the volume of a convex body in $\mathbb{R}^n$, given by a membership oracle, to relative error $\varepsilon$ with $O^\ast(n^4)$ oracle calls, by simulated annealing through a sequence of log-concave densities sampled with the hit-and-run walk.

**Theorem (Lovász and Vempala, 2006).** Let $n \ge 2$ and let $K \subseteq \mathbb{R}^n$ be a convex body (compact, convex, with nonempty interior) given by a membership oracle, one call of which answers whether a query point $x \in \mathbb{R}^n$ lies in $K$, together with a point $x_0$ and radii $0 < r \le R$ such that $x_0 + r B^n \subseteq K \subseteq R B^n$, where $B^n$ is the closed Euclidean unit ball. There is a randomized algorithm that, given $\varepsilon, \delta \in (0, 1)$, outputs a number $V$ with

$$
\Pr\big[(1 - \varepsilon)\operatorname{vol}(K) \le V \le (1 + \varepsilon)\operatorname{vol}(K)\big] \ge 1 - \delta,
$$

using $O^\ast(n^4)$ membership-oracle calls, where the $O^\ast$ notation suppresses factors polynomial in $\log n$, $\log(R/r)$, $\varepsilon^{-1}$ and $\log \delta^{-1}$.

## Expansion

After bringing $K$ to near-isotropic position, the algorithm considers the densities $f_i(x) \propto e^{-a_i \langle c, x \rangle}$ restricted to $K$ (in the paper, exponential functions along one coordinate after lifting $K$ to a cone), with a cooling schedule $a_0 > a_1 > \dots > a_m$ of length $m = O^\ast(\sqrt n)$, chosen so that $\int_K f_{i+1} / \int_K f_i$ has bounded relative variance under samples of $f_i$. The volume is the product of these ratios times an easily computed initial integral. Each ratio is estimated from $O^\ast(\sqrt n)$ samples, and each sample of the log-concave density $f_i$ is produced by the hit-and-run walk started from the previous sample, which is a warm start; hit-and-run mixes from a warm start in $O^\ast(n^3)$ steps, each step costing $O^\ast(1)$ oracle calls. Multiplying gives $O^\ast(\sqrt n \cdot \sqrt n \cdot n^3) = O^\ast(n^4)$.

The mixing analysis bounds the $s$-conductance of hit-and-run for log-concave densities by an isoperimetric inequality, and the Lovász–Simonovits theorem converts this into a total-variation bound from warm starts.

Key unstated prerequisites needed before this node is ready for formalization:

- Log-concave densities on $\mathbb{R}^n$ and the facts that their restrictions to convex sets and their marginals are log-concave.
- The variance lemma for consecutive annealing densities: for $a' = a(1 - 1/\sqrt n)$ the ratio estimator has relative variance $O(1)$.
- Warm-start mixing of hit-and-run for log-concave densities in near-isotropic position in $O^\ast(n^3)$ steps, via an isoperimetric inequality and $s$-conductance.
- The Lovász–Simonovits bound turning $s$-conductance into a total-variation mixing bound from an $M$-warm start.

## Depends on

None.

## Proof depends on

- [Log-concave function on $\mathbb{R}^d$](../../../../Probability/distributions/discrete/convolution-of-discrete-log-concave-distribution/is-log-concave-function.md)
- [s-Conductance and M-warm initial distributions](../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/s-conductance-and-warm-start-mixing.md)
- [Lovász–Simonovits s-conductance mixing bound](../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/lovasz-simonovits-conductance-mixing-bound.md)

## Sources

- L. Lovász and S. Vempala, "Simulated annealing in convex bodies and an $O^\ast(n^4)$ volume algorithm", Journal of Computer and System Sciences 72(2) (2006), 392–417, [https://doi.org/10.1016/j.jcss.2005.08.004](https://doi.org/10.1016/j.jcss.2005.08.004) (main result, as stated in the abstract: volume computation with $O^\ast(n^4)$ oracle calls).
