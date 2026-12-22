# Least annular width for zero-free disc interpolation

Given distinct nodes $z_1,\ldots,z_n\in\mathbb D$, $n\ge1$, and nonzero complex values $w_j$, find a zero-free holomorphic interpolant $f$ minimizing

$$T(f)=\sup_{z\in\mathbb D}\big|\log |f(z)|\big|.$$

This controls both $f$ and its reciprocal; it does not bound the imaginary part of its logarithm. The symmetric target annulus at width $T$ has radii $e^{-T},e^T$. If all $w_j=w$, the unique minimizer is the constant $w$ and the minimum is $|\log|w||$. Otherwise the minimum $T_*$ exists and is strictly greater than $A=\max_j|\log|w_j||$.

Choose real arguments $\alpha_j$ of the values and set $u_j=\log|w_j|+i\alpha_j$. Each interpolant $f$ has a holomorphic logarithm $h$ on $\mathbb D$ normalized by $h(z_1)=u_1$; its node values $h(z_j)=u_j+2\pi ik_j$ give the integer vector $k$, with $k_1=0$, called the normalized lift of $f$. For a trial $T>A$ let $\rho_j=|(z_j-z_1)/(1-\bar z_1z_j)|$. Consider the following finite set of integer lifts $h_j=u_j+2\pi i k_j$:

$$k_1=0,\qquad |\alpha_j+2\pi k_j-\alpha_1|\le (4T/\pi)\operatorname{artanh}\rho_j\quad(2\le j\le n).$$

For each vector on the list set $b_j=\tan(\pi h_j/(4T))$ and form the Hermitian matrix

$$K_{ij}(T,k)=\frac{1-b_i\bar b_j}{1-z_i\bar z_j}.$$

There is an interpolant with $T(f)\le T$ **if and only if** at least one of these matrices is positive semidefinite. A width $T$ is feasible if some interpolant has $T(f)\le T$, and a lift $k$ with $k_1=0$ is feasible at $T>A$ if $K(T,k)$ is positive semidefinite. For nonconstant data no width $T\le A$ is feasible. To search for the minimum over the whole half-line it suffices to generate the integer list once at the explicit upper bound

$$T_0=1+\sum_j |u_j|\prod_{m\ne j}\frac{1+|z_m|}{|z_j-z_m|}.$$

For nonconstant data the least feasible width $T_*$ is the first $T\in(A,T_0]$ with a positive semidefinite matrix. At this width **each feasible normalized lift has exactly one minimizer**: $f=\exp(\Phi_{T_*}^{-1}(B))$, where $\Phi_T^{-1}$ inverts the bijection $\Phi_T(h)=\tan(\pi h/(4T))$ from the strip $|\operatorname{Re}h|<T$ onto $\mathbb D$, and $B$ is a finite Blaschke product of degree at most $n-1$, that is, a unimodular constant times at most $n-1$ factors $(z-a)/(1-\bar az)$ with $|a|<1$. Different feasible lifts give different functions, so the set of minimizers is finite but need not be a singleton.

For $n=2$ nodes with distinct unimodular values $w_1,w_2$, let $\delta\in(0,\pi]$ be their smaller angular separation and let $\rho=\rho_2$. Then $T_*=\pi\delta/(4\operatorname{artanh}\rho)$. There is one minimizer if $\delta<\pi$ and exactly two if the values are antipodal.

## Depends on

- [The open unit disc $D$](d.md)
- [Blaschke products](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-product.md)
- [Complex tangent](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-tangent.md)

## Proof depends on

- [Schwarz–Pick lemma, derivative form](../schwarz-pick-lemma/norm-deriv-div-one-sub-sq-le-of-maps-to.md)
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](../schwarz-pick-lemma/schwarz-lemma.md)
- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)
- [Schwarz–Pick lemma](../schwarz-pick-lemma/schwarz-pick.md)

## Expansion

A good expansion links:

- a page for the Nevanlinna–Pick interpolation theorem on the disc: solvability exactly when the Pick matrix is positive semidefinite, and a unique solution, a finite Blaschke product of degree equal to the rank, when that matrix is singular;
- a page showing that $\zeta\mapsto\tan\zeta$ maps the strip $|\operatorname{Re}\zeta|<\pi/4$ bijectively onto the disc, using the [complex tangent](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-tangent.md);
- a page for holomorphic logarithms of zero-free holomorphic functions on the [disc](d.md), normalized at one node;
- a page bounding the displacement of a holomorphic map from the disc into a strip by the hyperbolic distance, from the [Schwarz–Pick lemma in derivative form](../schwarz-pick-lemma/norm-deriv-div-one-sub-sq-le-of-maps-to.md) and [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md), which makes the list of lifts finite;
- a page for the reduction of the width-$T$ problem for one lift to a Pick problem with values $b_j=\tan(\pi h_j/(4T))$;
- a page for the interpolation bound $T_0$ and the existence of the least width $T_*>A$ for nonconstant data;
- a page for the minimizers at $T_*$: one for each feasible lift, the strip map composed with a [Blaschke product](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-product.md) of degree at most $n-1$;
- a page for the two-node formula $T_*=\pi\delta/(4\operatorname{artanh}\rho)$ with its count of minimizers.

## Sources

- The main result is derived here.
