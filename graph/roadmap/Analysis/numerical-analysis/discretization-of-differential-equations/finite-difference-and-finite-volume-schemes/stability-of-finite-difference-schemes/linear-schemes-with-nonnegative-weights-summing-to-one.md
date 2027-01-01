# Maximum principle for linear schemes with nonnegative weights

Let the grid be either the integers $\mathbb{Z}$ or the periodic grid $\mathbb{Z}/N\mathbb{Z}$ for an integer $N \ge 1$, on which indices are taken modulo $N$; write $G$ for the grid. Let $K \subset \mathbb{Z}$ be a finite set and let $(c_k)_{k \in K}$ be real coefficients with

$$c_k \ge 0 \quad (k \in K), \qquad \sum_{k \in K} c_k = 1,$$

so that $K$ is nonempty. The explicit linear one-step scheme with these coefficients maps a grid function $q^n : G \to \mathbb{R}$ to the grid function $q^{n+1}$ given by

$$q^{n+1}_j = \sum_{k \in K} c_k \, q^n_{j+k} \qquad (j \in G),$$

with the same coefficients at every grid point. If $q^n$ is bounded, then

$$\inf_{i \in G} q^n_i \le q^{n+1}_j \le \sup_{i \in G} q^n_i \qquad (j \in G).$$

On the periodic grid the infimum and the supremum are the minimum and the maximum of the $N$ values. On the infinite grid the bound is stated for bounded data only; for unbounded data the infimum or the supremum is infinite.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Accuracy, stability and monotonicity of the Lax–Friedrichs scheme](lax-friedrichs-scheme-for-linear-advection.md): its monotonicity clause is the case $K = \{-1, 1\}$, $c_{\pm 1} = (1 \mp \nu)/2$, $|\nu| \le 1$.
- [Godunov's order barrier for linear monotone schemes](godunov-order-barrier-for-linear-monotone-schemes.md): on the integer grid $\mathbb{Z}$, nonnegative coefficients are exactly monotonicity preservation for such schemes, and they limit the order of accuracy.
- [Discrete maximum principle for the θ-scheme for the heat equation](discrete-maximum-principle-for-the-theta-scheme.md): the corresponding bound for the Dirichlet initial-boundary-value problem, including implicit schemes.
- [Convex-combination form of an FTCS step](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/time-stepping/numerical-time-stepping-for-odes-and-diffusion/ftcs-step-convex.md) and [FTCS preserves nonnegativity](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/time-stepping/numerical-time-stepping-for-odes-and-diffusion/ftcs-step-nonneg.md): the periodic heat step with $c = (r, 1 - 2r, r)$, $0 \le r \le \frac12$.
- [Upwind step preserves nonnegativity](../upwind-advection-of-a-traveling-wave-and-its-nod/upwind-step-nonneg.md), [Upwind step conserves mass](../upwind-advection-of-a-traveling-wave-and-its-nod/upwind-step-mass-eq.md) and [Max-norm nonexpansiveness of the periodic upwind update](../upwind-advection-of-a-traveling-wave-and-its-nod/upwind-norm-le.md): the periodic upwind step with $c = (\nu, 1 - \nu)$, $0 \le \nu \le 1$.
- [Periodic upwind–diffusion scheme](../upwind-scheme/finite-volume-schemes-for-transport/periodic-upwind-diffusion-scheme.md): the periodic three-point case $c_{-1} = \nu + \mu$, $c_0 = 1 - \nu - 2\mu$, $c_1 = \mu$ with $\nu \ge 0$, $\mu \ge 0$ and $\nu + 2\mu \le 1$, together with conservation of $\sum_j u^n_j$.
- [Periodic conservation for linear schemes with total weight one](periodic-conservation-for-linear-schemes-with-total-weight-one.md): the conservation of $\sum_j q^n_j$ on the periodic grid, still to be expanded.
- [Monotone conservative three-point schemes and the Crandall–Tartar L¹ contraction](../conservative-finite-volume-schemes/monotone-conservative-schemes-and-l1-contraction.md): the same bounds for nonlinear monotone three-point schemes in conservation form.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 3.5, formula (3.5.1), p. 135: the explicit scalar one-step formula $v^{n+1}_j = \sum_{\mu=-\ell}^{r} \alpha_\mu v^n_{j+\mu}$ with fixed coefficients on the infinite grid. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
- L. R. Hellevik, *Numerical Methods for Engineers*, NTNU, Section 7.3, criterion for positive coefficients, Equations (7.18)–(7.21): a sum $a_1 x_1 + \dots + a_k x_k$ with positive coefficients of total one lies between the smallest and the largest of the $x_i$; the section applies this to the explicit FTCS heat scheme, whose new value then lies between the extremes of the three old values it combines, and presents the criterion as a test for explicit schemes in general. <https://leifh.folk.ntnu.no/teaching/tkt4140/>
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 5, Section 1.1, p. 87: for the forward-centered scheme for the heat equation on the unit square with $4k/h^2 \le 1$, the five coefficients of the update are nonnegative and add to $1$, which bounds the maximum of $|U|$ at the new time level by its maximum at the previous level (plus a source term). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- R. Eymard, T. Gallouët and R. Herbin, *Finite Volume Methods*, in P. G. Ciarlet and J.-L. Lions (eds.), *Handbook of Numerical Analysis*, Vol. VII, North-Holland, 2000, pp. 713–1020; updated manuscript of January 2019, HAL hal-02100732v3, Section 20.2, p. 128 (the upwind finite difference scheme on the line under $k \le \inf_i h_{i-1/2}$ writes $u^{n+1}_i$ as a convex combination of $u^n_i$ and $u^n_{i-1}$, so that by induction the bounds of the initial data hold at every step) and Lemma 26.1 with its proof, pp. 161–162 (writing $u^{n+1}_K$ as a convex combination of $u^n_K$ and the neighbouring values gives $\inf_L u^n_L \le u^{n+1}_K \le \sup_L u^n_L$). <https://hal.science/hal-02100732v3>
- Mathlib, `Finset.centerMass_le_sup` and `Finset.inf_le_centerMass`, with `Finset.centerMass_eq_of_sum_1`: a combination with nonnegative weights of total weight one lies between the minimum and the maximum of the combined values (the bound above, applied to the values $q^n_{j+k}$, $k \in K$). <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Combination.lean#L141>
