# Relative oscillation counts the difference of two spectral counts

Let $L_j u=r_j^{-1}(-(p_j u^{\prime})^{\prime}+q_j u)$ be two regular real Sturm–Liouville operators on the same finite $[a,b]$. Use $p_j\in C^1$, $q_j,r_j\in C$, $p_j,r_j>0$, and the same separated boundary angles $\alpha\in[0,\pi)$ at $a$ and $\beta\in(0,\pi]$ at $b$. At either endpoint with angle $\eta$ the condition is $\cos\eta\,u-\sin\eta\,p_j u^{\prime}=0$. For real $\lambda_j$ let $u_{j,a}$ and $u_{j,b}$ solve $L_j u=\lambda_j u$ with states normalized to $(\sin\alpha,\cos\alpha)$ at $a$ and $(\sin\beta,\cos\beta)$ at $b$, respectively.

Write $N_j^{<}(t)$ and $N_j^{\le}(t)$ for the numbers of eigenvalues of $L_j$ strictly below and at most $t$, respectively. Then

$$N_1^{<}(\lambda_1)-N_0^{\le}(\lambda_0)=\mathcal F(u_{0,a},u_{1,b})=\mathcal F(u_{0,b},u_{1,a}).$$

The operators need not be ordered, and neither do their two spectral parameters. The upper count omits its cutoff; the subtracted count includes its cutoff.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](../../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md)
- [Prüfer coordinates of a nonzero solution](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
- [Mixed Wronskian of two regular Sturm–Liouville solutions](mixed-wronskian-of-two-weighted-equations.md)
- [Weighted number of Wronskian sign flips from endpoint phases](signed-count-from-endpoint-phase-differences.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [The mixed Wronskian vanishes exactly at alignment of the two boundary states](relative-phase-at-a-zero-of-the-mixed-wronskian.md): at a fixed position a common boundary line is detected by coincidence of the two phases modulo a half-turn. For a solution shot from one boundary, satisfying the opposite boundary condition selects an eigenvalue.
- [Weighted number of Wronskian sign flips from endpoint phases](signed-count-from-endpoint-phase-differences.md): apply the endpoint ceiling/floor count to the relative phase for a left shot of one operator and a right shot of the other. Interchanging which operator supplies the left shot gives the second expression, without reversing the argument order of the signed count.
- [Endpoint Prüfer phases at the ordered Sturm–Liouville eigenvalues](endpoint-prufer-phases-at-eigenvalues.md)
- [The strict spectral count from the left shooting phase](strict-spectral-count-from-left-shooting-phase.md)

## Expansion


The endpoint shooting phases now identify the levels reached at each eigenvalue, and the left shooting phase gives the strict spectral count. The remaining step is to reconcile the right-shot phase normalization with the endpoint floor and ceiling, then show for each pairing in (5.100) why the cutoff for $L_1$ is excluded and the cutoff for $L_0$ is included.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=182), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.5, Theorem 5.22, p. 172, (5.100); endpoint normalization in §5.4, (5.55) and (5.62), pp. 156, 158; compare Lemmas 5.14 and 5.16 and Theorem 5.18, pp. 167–170.
