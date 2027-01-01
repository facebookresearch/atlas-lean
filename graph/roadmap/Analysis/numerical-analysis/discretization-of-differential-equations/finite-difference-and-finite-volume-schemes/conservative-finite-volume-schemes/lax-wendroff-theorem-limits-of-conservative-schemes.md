# Lax–Wendroff theorem: bounded limits of conservative consistent three-point schemes are weak solutions

Let $f : \mathbb{R} \to \mathbb{R}$ be continuously differentiable, let $u_0 \in L^\infty(\mathbb{R})$, and let
$F : \mathbb{R}^2 \to \mathbb{R}$ be a numerical flux that is Lipschitz and consistent with $f$, $F(u, u) = f(u)$ for
every $u \in \mathbb{R}$, in the sense of
[Explicit conservative scheme with a consistent numerical flux](explicit-conservative-scheme-with-a-consistent-numerical-flux.md)
with $p = 0$ and $q = 1$, so that $F_{j+1/2}^n = F(U_j^n, U_{j+1}^n)$. Fix a mesh ratio $\lambda > 0$. Let
$\Delta x_1, \Delta x_2, \dots > 0$ with $\Delta x_k \to 0$, put $\Delta t_k = \lambda \, \Delta x_k$, and for each $k$
let $(U_j^{k,n})_{j \in \mathbb{Z}, \, n \ge 0}$ be the iterates of the explicit conservative scheme with numerical flux
$F$, mesh width $\Delta x_k$ and the cell averages

$$
U_j^{k,0} = \frac{1}{\Delta x_k} \int_{(j - 1/2) \Delta x_k}^{(j + 1/2) \Delta x_k} u_0(x) \, dx \qquad (j \in \mathbb{Z})
$$

as initial values, and let $u_k : \mathbb{R} \times [0, \infty) \to \mathbb{R}$ be its piecewise-constant approximation.
Suppose that:

1. the approximations are uniformly bounded: there is $M \ge 0$ with $|U_j^{k,n}| \le M$ for all $k \ge 1$, $n \ge 0$
   and $j \in \mathbb{Z}$;
2. $u_k \to u$ almost everywhere on $\mathbb{R} \times [0, \infty)$ for a function
   $u : \mathbb{R} \times [0, \infty) \to \mathbb{R}$.

Then $u$ is a weak solution of $u_t + f(u)_x = 0$ with initial data $u_0$ in the following integral sense: $u$ is essentially bounded on
$\mathbb{R} \times (0, \infty)$, and for every continuously differentiable $\varphi : \mathbb{R} \times [0, \infty) \to \mathbb{R}$
with compact support,

$$
\int_0^\infty \int_{\mathbb{R}} \bigl( u \, \partial_t \varphi + f(u) \, \partial_x \varphi \bigr) \, dx \, dt
+ \int_{\mathbb{R}} u_0(x) \, \varphi(x, 0) \, dx = 0.
$$

## Remarks

The source's claims beyond the statement above. Eymard, Gallouët and Herbin allow non-uniform admissible meshes, any
time steps tending to zero and a locally Lipschitz numerical flux (Theorem 21.2, p. 144 of the HAL version). They state
that the theorem still holds for $(2p+1)$-point schemes, whose interface flux depends on $U_{j-p+1}^n, \dots, U_{j+p}^n$,
and that this generalization is easy (Remark 21.6, p. 146, with (21.2), p. 134). The second part of their Theorem 21.2
adds that if the scheme satisfies discrete entropy inequalities with consistent locally Lipschitz entropy fluxes, then
$u$ is the entropy weak solution (p. 144). Gallouët, Herbin and Latché prove a multi-dimensional form on general meshes
of a bounded polyhedral domain (Theorem 5.1, Section 5, p. 9 of the HAL version): if the initial values are the cell
averages of $u_0$, the approximations and their fluxes converge in $L^1$, the face fluxes $F_\sigma^n$ differ from the
flux of each adjacent cell value by at most a constant times the jump across the face, and the meshes satisfy the
regularity conditions of their Lemmas 3.2 and 4.3, then the limit is a weak solution; they note that this needs no
bound on the total variation (Section 4, p. 8). Linders and Birken state the theorem for systems of conservation laws
and numerical fluxes of $p + q + 1$ arguments evaluated at the new time level, under $L^1$ convergence on bounded sets
and a uniform bound on the total variation of $u_k(\cdot, t)$ for $0 \le t \le T$, and note that the original proof
assumes bounded almost everywhere convergence (Section 2.2, p. 4, Assumption 1 and Theorem 1, p. 5 of
arXiv:2206.10943v1).

Other pages state these related results: the
[Crandall–Majda convergence of monotone schemes](crandall-majda-convergence-of-monotone-schemes.md) to the entropy
solution, the [discrete entropy inequalities of E-schemes](osher-e-schemes-and-discrete-entropy-inequality.md), and
[total-variation-diminishing schemes](discrete-total-variation-and-tvd-schemes.md).

## Depends on

- [Explicit conservative scheme with a consistent numerical flux](explicit-conservative-scheme-with-a-consistent-numerical-flux.md)

## Proof depends on

- [Discrete weak form of an explicit conservative scheme](discrete-weak-form-of-a-conservative-scheme.md), with $\varphi_j^n = \varphi(j \Delta x_k, n \Delta t_k)$.
- [Bounded convergence theorem, $L^1$ form](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/bounded-convergence-theorem/tendsto-integral-norm-sub-of-bounded-con.md), for $L^1$ convergence of $u_k$ and $f(u_k)$ on compact sets.
- [Translations of an L¹-convergent sequence are uniformly L¹-continuous](translations-of-an-l1-convergent-sequence.md), applied in $x$ to $u_k$ cut off to compact sets, to show that the interface fluxes $F_{j+1/2}^n$ and the values $f(U_j^n)$ have the same limit.
- [Mean value theorem](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the uniform convergence of the difference quotients of $\varphi$ to its partial derivatives.

## Related topics

- [Integral weak solution of a scalar conservation law](../../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/weak-solution-of-scalar-conservation-law.md)

## Sources

- R. Eymard, T. Gallouët and R. Herbin, Finite volume methods, in P. G. Ciarlet and J.-L. Lions (eds.), *Handbook of Numerical Analysis* VII, North-Holland, 2000, 713–1020, <https://doi.org/10.1016/S1570-8659(00)07005-8> (published version not read; unverified); authors' updated version of January 2019: HAL open archive ([hal-02100732v3](https://hal.science/hal-02100732v3)): Theorem 21.2 (Lax–Wendroff), first part, p. 144 of that version, with Assumption 21.1 and the scheme (21.1)–(21.5), pp. 134–135, the admissible meshes of Definition 20.1, p. 129, and the weak solution of Definition 19.2, (19.3), p. 124. Uniform cells, $\Delta t_k = \lambda \, \Delta x_k$ and a Lipschitz numerical flux are the case of the theorem this page states.
- T. Gallouët, R. Herbin and J.-C. Latché, On the weak consistency of finite volumes schemes for conservation laws on general meshes, *SeMA Journal* 76 (2019) 581–594, <https://doi.org/10.1007/s40324-019-00194-x>, authors' version: HAL open archive ([hal-02055794v2](https://hal.science/hal-02055794v2)): Section 1, p. 1 of that version, states the theorem on uniform one-dimensional grids for approximations that are bounded and converge almost everywhere, and credits it to Lax and Wendroff; Theorem 5.1 and its proof, Section 5, pp. 9–11, prove a multi-dimensional form for a numerical flux on each cell face compared with the two adjacent cell values.
- V. Linders and P. Birken, Locally conservative and flux consistent iterative methods, *SIAM Journal on Scientific Computing*, 2024, <https://doi.org/10.1137/22M1503348> (published version not read; unverified); preprint: [arXiv:2206.10943v1](https://arxiv.org/abs/2206.10943v1), Section 2.2, pp. 4–5: the theorem for numerical fluxes of $p + q + 1$ arguments evaluated at the new time level, under a total-variation bound.
- P. D. Lax and B. Wendroff, Systems of conservation laws, *Communications on Pure and Applied Mathematics* 13 (1960) 217–237, <https://doi.org/10.1002/cpa.3160130205> (not read; unverified).
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press, 2002, <https://doi.org/10.1017/CBO9780511791253> (not read; unverified).
