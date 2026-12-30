# Crandall–Majda convergence of monotone three-point schemes to Kružkov entropy solutions

Any consistent, locally Lipschitz, monotone conservative three-point finite-volume scheme converges in $L^1_{\mathrm{loc}}$ as $\Delta x, \Delta t \to 0$ (at fixed mesh ratio $\lambda$) to the unique Kružkov entropy solution of the scalar conservation law.

Let $f \in C^1(\mathbb{R})$, let $u_0 \in L^\infty(\mathbb{R}) \cap L^1(\mathbb{R}) \cap \mathrm{BV}(\mathbb{R})$ take values in $[a, b]$, and let $\mathcal{H}$ be a consistent, locally Lipschitz, conservative three-point scheme that is monotone on $[a, b]$ at fixed mesh ratio $\lambda = \Delta t / \Delta x > 0$. Let $u_{\Delta x}(x, t)$ be the piecewise-constant space-time reconstruction of the iterates $U_j^n$ with cell-averaged initial data $U_j^0 = \frac{1}{\Delta x} \int_{(j-1/2)\Delta x}^{(j+1/2)\Delta x} u_0(x)\,dx$. Then as $\Delta x \to 0$:

$$
u_{\Delta x} \longrightarrow u \quad \text{in } L^1_{\mathrm{loc}}(\mathbb{R} \times [0, T]) \quad \text{and} \quad \sup_{0 \le t \le T} \|u_{\Delta x}(\cdot, t) - u(\cdot, t)\|_{L^1(\mathbb{R})} \longrightarrow 0,
$$

where $u$ is the unique Kružkov entropy solution of $u_t + f(u)_x = 0$ with initial data $u_0$. Moreover, Kuznetsov's error theory establishes an $O(\sqrt{\Delta x})$ convergence rate in $L^1$ for monotone schemes, while nonlinear monotone schemes are restricted to at most first-order accuracy (Harten–Hyman–Lax 1976).

## Depends on

- [Monotone conservative three-point schemes and the Crandall–Tartar L¹ contraction](monotone-conservative-schemes-and-l1-contraction.md)
- [The conservative update and consistency of the numerical flux $F$](conservative-three-point-finite-volume-scheme.md)
- [Distributional total variation and $\mathrm{BV}(\mathbb{R})$](../../../../function-spaces/variational-and-total-variation-regularization/multidimensional-total-variation-and-bv-space.md)
- [Kružkov entropy inequalities and the initial trace in one space dimension](../../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Proof depends on

- [Monotone conservative three-point schemes and the Crandall–Tartar L¹ contraction](monotone-conservative-schemes-and-l1-contraction.md) — the uniform $L^\infty$ and spatial $\mathrm{BV}$ bounds on the iterates.
- [$L^1$ compactness of bounded $\mathrm{BV}$ families on bounded intervals](../../../../function-spaces/variational-and-total-variation-regularization/bv-lower-semicontinuity-and-compactness.md)
- [Arzelà–Ascoli compactness of closed equicontinuous families with compact target](../../../../../Topology/uniform-spaces/arzel-ascoli-for-bounded-continuous-functions/compactness-of-a-closed-equicontinuous-family.md)
- [Kružkov's $L^1$ contraction and uniqueness up to almost-everywhere equality](../../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md)
- [The further-subsequence criterion for convergence to a prescribed limit](../../../../../Topology/not-yet-classified/further-subsequence-criterion/tendsto-iff-all-subseq-have-further-subs.md)

## Expansion

- The discrete Kružkov inequality for each constant $k$, with the monotone scheme's numerical entropy flux $G(u,v;k)=F(u\vee k,v\vee k)-F(u\wedge k,v\wedge k)$:

    $$
    |U_j^{n+1}-k| \le |U_j^n-k| - \lambda\bigl(G(U_j^n,U_{j+1}^n;k)-G(U_{j-1}^n,U_j^n;k)\bigr).
    $$

- Subsequential compactness of the reconstructions in $L^1(\mathbb{R})$ uniformly on $[0,T]$ as $\Delta x\to 0$, with $L^1$-continuous limits, and the discrete time-continuity estimate with a mesh-independent constant $C$:

    $$
    \Delta x \sum_j |U_j^{n+1}-U_j^n| \le C\,\Delta t\,\mathrm{TV}(u_0).
    $$

- The entropy form of the Lax–Wendroff theorem: all Kružkov inequalities and the initial trace $u_0$ for every $L^1_{\mathrm{loc}}$ limit of the reconstructions.

## Sources

- [M. G. Crandall and A. Majda, Monotone difference approximations for scalar conservation laws, *Math. Comp.* 34 (1980), 1–21](https://doi.org/10.1090/S0025-5718-1980-0551288-3), Theorem 1, pp. 2–4, and Section 4, pp. 8–12.
- [N. N. Kuznetsov, Accuracy of some approximate methods for computing the weak solutions of a first-order quasi-linear equation, *USSR Comput. Math. Math. Phys.* 16 (1976), 105–119](https://doi.org/10.1016/0041-5553(76)90046-X), Theorems 1–2, pp. 108–116.
- [A. Harten, J. M. Hyman, and P. D. Lax, On finite-difference approximations and entropy conditions for shocks, *Comm. Pure Appl. Math.* 29 (1976), 297–322](https://doi.org/10.1002/cpa.3160290305), Section 3, pp. 308–314.
