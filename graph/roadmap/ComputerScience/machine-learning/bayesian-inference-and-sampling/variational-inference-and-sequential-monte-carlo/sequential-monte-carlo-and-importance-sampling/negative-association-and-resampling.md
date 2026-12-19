# Gerber-Chopin-Whiteley theory of resampling schemes

Unbiased resampling schemes whose offspring counts are negatively associated and satisfy a tail condition give consistent resampled particle approximations; systematic resampling becomes consistent after Hilbert-curve ordering, and Hilbert-ordered stratified resampling has variance o(1/N).

**Theorem (Gerber–Chopin–Whiteley).** Call $\mathcal{X}\subseteq\mathbb{R}^d$ cubifiable if $\mathcal{X}=\times_{i\le d}\mathcal{X}_i$ with strictly increasing $C^1$-diffeomorphisms $\psi_i:\mathcal{X}_i\to(0,1)$, and write $\psi=(\psi_1,\dots,\psi_d)$. A resampling scheme maps a weighted sample $z=(x^n,W^n)_{n\le N}$ to $N^{-1}\sum_n\#^n\delta_{x^n}$ with offspring counts $\#^n$; it is unbiased if $E[\#^n]=NW^n$, and it is consistent for a class of limits if $\sum_nW^{n,N}\delta_{x^{n,N}}\Rightarrow\pi$ almost surely implies that the resampled measures converge weakly to $\pi$ almost surely. Let $\Delta^n=\#^n-NW^n$.

1. If an unbiased scheme satisfies (H1) for every $N$ and $z$ the counts $(\#^n)_{n\le N}$ are negatively associated, and (H2) there are $r_N=O(N/\log N)$ with $\sup_z\sum_nE[(\Delta^n)^2]\le r_NN$ for large $N$ and $\sum_N\sup_zP(\max_n|\Delta^n|>r_N)<\infty$, then it is consistent for all $\pi$ with a bounded continuous density whose image under some such $\psi$ has a bounded continuous density on $(0,1)^d$. Multinomial, residual, stratified and SSP resampling satisfy (H1)–(H2); systematic resampling does not satisfy (H1) and is not consistent in this sense.
2. If the particles are first ordered along the Hilbert curve of $\psi(x^n)$, stratified and systematic resampling are consistent for every $\pi$ with $\pi\circ\psi^{-1}$ having a bounded continuous density on $(0,1)^d$.
3. For Hilbert-ordered stratified resampling: if moreover $\pi$ has a strictly positive density and $\max_nW^{n,N}\to0$ almost surely, then $\mathrm{Var}(\rho^*_{\mathrm{strat}}(\zeta^N)(\varphi)\mid\zeta^N)=o(1/N)$ almost surely for every bounded continuous $\varphi$; and if $|\varphi\circ\psi^{-1}(x)-\varphi\circ\psi^{-1}(y)|\le C\|x-y\|_2^\gamma$ with $\gamma\in(0,1]$, then for every $N\ge1$ and every $z$,

$$
\mathrm{Var}\bigl[\rho^*_{\mathrm{strat}}(z)(\varphi)\bigr]\le\bigl(2\sqrt{d+3}\bigr)^{2\gamma}\frac{C^2}{N^{1+\gamma/d}} .
$$

Negative association and unbiasedness alone do not bound the conditional variance by that of multinomial resampling: with $N=2$ and equal weights, offspring $(2,0)$ or $(0,2)$ with probability $\tfrac12$ each are unbiased and negatively associated, but give variance $1$ for test values $(1,-1)$ instead of $\tfrac12$. The improved variance bounds in part 3 are for Hilbert-ordered stratified resampling only.

## Expansion

For part 1, reduce consistency to the uniform smallness of partial sums $\max_m|N^{-1}\sum_{n\le m}\Delta^{\sigma(n)}|$ along a Hilbert-curve ordering of the inputs, used only as a proof device, and bound these partial sums with Shao's maximal inequality for negatively associated variables, the second-moment part of (H2) and Borel–Cantelli with its tail part. Verify (H1)–(H2) for multinomial, residual, stratified and SSP schemes from their constructions, and exhibit a counterexample for systematic resampling. For parts 2 and 3, express the resampled measure through the inverse CDF along the Hilbert curve and bound the discrepancy of the stratified points, using the generalized Koksma–Hlawka inequality with the $1/d$-Hölder continuity of the Hilbert curve for the variance bound.

## Depends on

- [Convergence of the bootstrap particle filter](../../../../../Probability/statistical-estimation/data-assimilation/bootstrap-particle-filter-convergence.md)

## Proof depends on

- [Convergence of the bootstrap particle filter](../../../../../Probability/statistical-estimation/data-assimilation/bootstrap-particle-filter-convergence.md)
- [Chopin's central limit theorem for sequential Monte Carlo](clt-for-sequential-monte-carlo.md)

## Sources

- M. Gerber, N. Chopin and N. Whiteley, *Negative association, ordering and convergence of resampling methods*, Annals of Statistics 47(4) (2019), 2236–2260, <https://doi.org/10.1214/18-AOS1746>.
