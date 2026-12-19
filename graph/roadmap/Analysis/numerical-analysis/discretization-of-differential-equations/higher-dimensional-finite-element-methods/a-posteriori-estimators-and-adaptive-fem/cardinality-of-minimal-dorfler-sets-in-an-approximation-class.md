# Cardinality of minimal Dörfler sets for solutions in an approximation class

When the solution and the right-hand side can be approximated at an algebraic rate $s$ in the total error, every marked set of minimal cardinality in the adaptive loop has at most as many elements as the current total error to the power $-1/s$ demands, up to constants.

In the setting of [the adaptive loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md), let $\theta_*$ be the threshold of [Dörfler property of the refined elements under total-error reduction](dorfler-property-of-refined-elements-under-total-error-reduction.md), let $\theta \in (0, \theta_*)$, and let each marked set $\mathcal{M}_k$ have minimal cardinality among the subsets of $\mathcal{T}_k$ with Dörfler's property. For a real number $N \ge 0$ let

$$
\sigma(N) := \inf_{\mathcal{T} \in \mathbb{T}_N} \, \inf_{V \in \mathbb{V}(\mathcal{T})} \bigl( \|\nabla(u - V)\|_{L^2(\Omega)}^2 + \operatorname{osc}_{\mathcal{T}}(f)^2 \bigr)^{1/2},
$$

and for $s > 0$ let $|(u, f)|_s := \sup_{N > 0} N^s \sigma(N) \in [0, \infty]$. If $|(u, f)|_s < \infty$, then there is a constant $C > 0$, depending only on $\mathcal{T}_0$, $r$, $b$ and $s$, such that every $k \ge 0$ with $\|\nabla(u - U_k)\|_{L^2(\Omega)}^2 + \operatorname{osc}_k^2 > 0$ satisfies

$$
\#\mathcal{M}_k \le C \Bigl( 1 - \frac{\theta^2}{\theta_*^2} \Bigr)^{-\frac{1}{2s}} |(u, f)|_s^{1/s} \, \bigl( \|\nabla(u - U_k)\|_{L^2(\Omega)}^2 + \operatorname{osc}_k^2 \bigr)^{-\frac{1}{2s}} .
$$

## Depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)
- [Dörfler property of the refined elements under total-error reduction](dorfler-property-of-refined-elements-under-total-error-reduction.md)

## Proof depends on

- [Dörfler property of the refined elements under total-error reduction](dorfler-property-of-refined-elements-under-total-error-reduction.md)
- [Overlay of two conforming bisection refinements](overlay-of-conforming-bisection-refinements.md)
- [Global upper and lower bounds for the volume-scaled residual estimator](global-bounds-for-the-volume-scaled-residual-estimator.md)
- [Galerkin orthogonality](../../c-a-s-lemma/galerkin-orthogonality.md)

## Remarks

The source's claims beyond the statement above. The source writes the bound with the factor $C_D^{1/(2s)}$ explicit, where $C_D$ is the constant of its quasi-optimality of the total error (Lemma 5.2), and hides in its constant only quantities that depend on the shape regularity of $\mathcal{T}_0$, on $b$ and on $r$. The proof compares $\mathcal{T}_k$ with a triangulation of $\mathbb{T}$ that reaches a fixed fraction of the current total error with few elements and applies the Dörfler property of the refined elements of their overlay. To bound the total error of the Galerkin solution on the overlay by that of the approximation on the comparison triangulation, it argues as in Lemma 5.2 (Galerkin orthogonality and the oscillation bound of Corollary 3.5), now with the monotonicity of the oscillation under refinement (Remark 2.1), since the overlay refines the comparison triangulation; the source credits the use of minimal cardinality to Stevenson (2007).

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §2.4, Remark 2.1, §5.1, the approximation class $\mathbb{A}_s$, Lemma 5.2 and Assumption 5.8(b), and §5.2, Lemma 5.10 with its proof, with $A = I$ and $c = 0$.
- R. Stevenson, Optimality of a standard adaptive finite element method, *Found. Comput. Math.* 7 (2007), 245–269 (not read; unverified).
