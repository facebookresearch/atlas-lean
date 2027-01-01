# Unbounded Fourier sums at a fixed point

Let $X$ be the space of continuous $2\pi$-periodic functions $f:\mathbb R\to\mathbb C$ with the supremum norm. For each fixed $x\in\mathbb R$, the set

$$
E_x=\{f\in X:\sup_{N\ge0}|S_N f(x)|=+\infty\}
$$

is a dense $G_\delta$ in $X$: it is a countable intersection of open sets and meets every nonempty open set.

## Depends on

- [Symmetric Fourier partial sums](../fourier-partial-sum.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Supremum norm of a continuous map on a compact space](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/supremum-norm.md)

## Proof depends on

- [Norm of the Fourier partial sum functional at zero](norm-of-fourier-summation-at-zero.md)
- [The Dirichlet kernels have divergent $L^1$ norms and bounded Fourier coefficients](../../fourier-coefficients/riemann-lebesgue-lemma/dirichlet-kernels-test-the-circle-coefficient-norm.md): only the divergence of the normalized integral of the absolute value is needed.
- [Translation of a Lebesgue interval integral](translation-of-a-lebesgue-interval-integral.md): the substitution $s=t+x$ shifts the endpoints to $x$ and $2\pi+x$.
- [A constant left factor in an interval integral](constant-left-factor-in-an-interval-integral.md): pull out $e^{ikx}$ in the translated coefficient.
- [The integral over one period is independent of the starting point](integral-over-a-period.md): reset the shifted integral to $[0,2\pi]$ by periodicity.
- [Completeness of continuous functions in the maximum norm](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/maximum-norm-completeness.md): on the interval $[0,2\pi]$ before imposing equality at the endpoints.
- [Pointwise bound by the uniform norm](pointwise-bound-by-the-uniform-norm.md): applied to differences at the endpoints.
- [The set where two continuous maps into a Hausdorff space agree is closed](../../../../../Topology/general-topology/hausdorff-separation/hausdorff-agreement-set-closed.md)
- [Completeness of a closed subset](completeness-of-a-closed-subset.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [Baire category theorem for completely pseudometrizable spaces](../../../../../Topology/general-topology/baire-category-theorem.md)
- [A countable intersection of open sets is a $G_\delta$](countable-open-intersection.md)

## Sources

- Paul Garrett, [*Fourier series, II*, §1](https://www-users.cse.umn.edu/~garrett/m/fun/notes_2012-13/05b_banach_fourier.pdf), University of Minnesota lecture notes, 25 September 2012, Corollary 1.0.1, proof, p. 2, especially the sets of functions with unbounded sums at the prescribed points.
- Mathlib, [`banach_steinhaus`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/BanachSteinhaus.lean#L40-L44). This is the uniform bound from pointwise boundedness, not the dense-set conclusion.
- Mathlib, [`BaireSpace.of_completelyPseudoMetrizable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Baire/CompleteMetrizable.lean#L27-L32).
