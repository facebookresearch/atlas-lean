# Further bounds for minimum volume estimation

Scott and Nowak study penalties for specific classes, the relation between error and symmetric difference, and a structural risk rule (MV-SRM) that penalizes volume as well as relaxing the empirical mass constraint.

## Expansion

- Specialize the MV-ERM bound to the VC and finite classes of §§2.1-2.2, keeping the tolerances in (5) and (7) and the failure probabilities in Corollaries 5 and 6.
- Separate the two directions of Theorem 10 for a probability reference measure $\mu$ and a law $P$ with density $f$ relative to $\mu$: compare $\mu(G_n\triangle G^*_\alpha)\to0$ with $\mathcal E(G_n)\to0$, checking the exact-mass threshold used for the converse in Appendix C as well as the no-tie condition $\mu\{f=\gamma_\alpha\}=0$.
- Define MV-SRM as in (15): minimize $\mu(G)+2\phi(G,S,\delta)$ over the empirical feasible class under A1 (a density $f$) and A2 (for every $0<\beta<1$ a minimum volume set of mass exactly $\beta$ exists).
- Check the oracle comparison claimed in Theorem 11, especially the case $\mu(\widehat G)<\mu^*_\alpha$ in Appendix D: (16) bounds the error with probability at least $1-\delta$ by $1+1/\gamma_\alpha$ times the infimum of $\mu(G)-\mu^*_\alpha+2\phi(G,S,\delta)$ over $G\in\mathcal G_\alpha$, where $\gamma_\alpha>0$ satisfies $\{f>\gamma_\alpha\}\subseteq G^*_\alpha\subseteq\{f\ge\gamma_\alpha\}$.
- Define the box-counting class of §6.1 on the Lebesgue unit cube $[0,1]^d$: the density is essentially bounded by $c_1$ and some minimum volume set has boundary meeting at most $c_2m^{d-1}$ cells of every regular grid of side $1/m$, for fixed $c_1,c_2>0$ and integers $m\ge1$.
- Specify the dyadic trees of §6.2 with at most $L$ bisections per coordinate per path and distinct labels on sibling leaves, and verify the uniform deviation claim of Proposition 14 for the penalty (19) summed over all leaves.
- Check the expected error rates claimed for (18)-(19) in Theorems 15 and 16: with $r_n=(\log n)/n$, $\delta_n=O(\sqrt{r_n})$ and $\log(1/\delta_n)=O(\log n)$, the two targets are:
    - $O(r_n^{1/d})$ uniformly over the box-counting class for $d\ge2$ and $2^{L(n)}\ge c r_n^{-1/d}$;
    - $O(r_n^{1/d'})$ uniformly over its laws with $2\le d'\le d$ relevant coordinates for $2^{L(n)}\ge c r_n^{-1}$, where a coordinate is relevant if varying it alone can change $f$.

Here each resolution bound is required for some $c>0$ and all sufficiently large $n$. The paper omits the proofs of Proposition 14 and Theorem 15 and sketches the argument for Theorem 16 (pp. 682-683).

## Depends on

- [Minimum volume at a prescribed mass](minimum-volume-set.md)
- [Distribution-free complexity penalty for a class of sets](minimum-volume-complexity-penalty.md)
- [Empirical risk minimization for minimum volume sets](minimum-volume-erm.md)
- [Strong consistency for minimum volume estimation](minimum-volume-consistency.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Mass and volume bounds for MV-ERM](minimum-volume-erm-bound.md)
- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md): countable-domain version of the VC step in §2.1.
- [Uniform deviation of the empirical risk over a finite class](../../generalization-bounds-and-concentration/measure-real-exists-abs-empirical-risk-s.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- C. D. Scott and R. D. Nowak, [*Learning Minimum Volume Sets*](https://jmlr.org/papers/volume7/scott06a/scott06a.pdf), Journal of Machine Learning Research 7 (2006), §§2.1-2.2, pp. 670-671; §§3.3-4, pp. 675-676 and Appendices C-D, pp. 697-700; §§6.1-6.4, pp. 679-683, (18)-(22).
