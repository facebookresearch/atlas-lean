# Quasi-optimal convergence rate of adaptive FEM

With a small enough Dörfler parameter and marked sets of minimal cardinality, the standard adaptive finite element loop for the Poisson problem reduces the total error (energy error plus oscillation) at the best algebraic rate in the number of elements that conforming bisection refinements allow.

In the setting of [the adaptive loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md), assume:

1. (**Cumulative closure bound**) there is a constant $C_0 > 0$ such that the triangulations of the loop satisfy $\#\mathcal{T}_k - \#\mathcal{T}_0 \le C_0 \sum_{j=0}^{k-1} \#\mathcal{M}_j$ for every $k \ge 1$. For the source's procedure $\mathrm{REFINE}$ and its condition on the refinement edges of $\mathcal{T}_0$, this bound, with $C_0$ depending only on $\mathcal{T}_0$ and $b$, is [Complexity of conforming refinement by bisection](complexity-of-refine-by-bisection.md), whose derivation is kept on that page;
2. $\theta \in (0, \theta_*)$, where $\theta_*$ is the threshold of [Dörfler property of the refined elements under total-error reduction](dorfler-property-of-refined-elements-under-total-error-reduction.md);
3. each marked set $\mathcal{M}_k$ has minimal cardinality among the subsets of $\mathcal{T}_k$ with Dörfler's property.

For a real number $N \ge 0$ let

$$
\sigma(N) := \inf_{\mathcal{T} \in \mathbb{T}_N} \, \inf_{V \in \mathbb{V}(\mathcal{T})} \bigl( \|\nabla(u - V)\|_{L^2(\Omega)}^2 + \operatorname{osc}_{\mathcal{T}}(f)^2 \bigr)^{1/2},
$$

and for $s > 0$ let $|(u, f)|_s := \sup_{N > 0} N^s \sigma(N)$, and $\Theta(\theta, s) := \theta^{-4s} \bigl( 1 - \theta^2 / \theta_*^2 \bigr)^{-1/2}$. If $|(u, f)|_s < \infty$ for some $s > 0$, then there are constants $C, C' > 0$, independent of $k$, such that every $k \ge 1$ with $\#\mathcal{T}_k > \#\mathcal{T}_0$ satisfies

1. (**Total error**)

    $$
    \bigl( \|\nabla(u - U_k)\|_{L^2(\Omega)}^2 + \operatorname{osc}_k^2 \bigr)^{1/2} \le C \, \Theta(\theta, s) \, |(u, f)|_s \, \bigl( \#\mathcal{T}_k - \#\mathcal{T}_0 \bigr)^{-s} ;
    $$

2. (**Estimator**)

    $$
    \eta_k \le C' \, \Theta(\theta, s) \, |(u, f)|_s \, \bigl( \#\mathcal{T}_k - \#\mathcal{T}_0 \bigr)^{-s} .
    $$

## Depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)
- [Dörfler property of the refined elements under total-error reduction](dorfler-property-of-refined-elements-under-total-error-reduction.md)

## Proof depends on

- [Contraction of the quasi-error in adaptive FEM](contraction-of-the-quasi-error-in-adaptive-fem.md)
- [Cardinality of minimal Dörfler sets for solutions in an approximation class](cardinality-of-minimal-dorfler-sets-in-an-approximation-class.md)
- [Global upper and lower bounds for the volume-scaled residual estimator](global-bounds-for-the-volume-scaled-residual-estimator.md)

## Remarks

The source's claims beyond the statement above. The source assumes the condition on the refinement edges of $\mathcal{T}_0$ (Assumption 5.8(c)); its proof uses that condition only through the closure bound of its Lemma 2.3, in (5.11). It says that the constant of the total-error bound depends on the data of the problem, on $b$ and on $\mathcal{T}_0$, and that the factor $\Theta(\theta, s)$ describes the behaviour as $\theta \to \theta_*$, $\theta \to 0$ or $s \to 0$ (Theorem 5.11). The bound for the estimator follows from its equivalence with the total error (Corollary 5.12). For coefficients that are piecewise polynomials, as here, membership of $(u, f)$ in the approximation class is equivalent to separate algebraic approximability of $u$ in the energy norm and of $f$ in the oscillation (Lemma 5.3), and the oscillation decays at least like $N^{-1/d}$ over $\mathbb{T}_N$, by quasi-uniform refinement (Lemma 5.4).

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §5.1, the approximation class $\mathbb{A}_s$, Lemmas 5.3 and 5.4 and Assumption 5.8, and §2.6, Lemma 2.3, and §5.3, Theorem 5.11 with its proof, (5.11), and Corollary 5.12, with $A = I$ and $c = 0$.
- C. Carstensen, M. Feischl, M. Page, and D. Praetorius, Axioms of adaptivity, *Comput. Math. Appl.* 67 (2014), 1195–1253, <https://doi.org/10.1016/j.camwa.2013.12.003> (not read; unverified); arXiv version [arXiv:1312.1171v1](https://arxiv.org/abs/1312.1171v1), §5.1, Proposition 5.1 and Consequence 5.2, pp. 27–28, which obtain quasi-optimal rates for the residual estimator of the conforming Poisson discretization from the abstract Theorem 4.1, with a range of marking parameters that does not depend on the efficiency constant.
