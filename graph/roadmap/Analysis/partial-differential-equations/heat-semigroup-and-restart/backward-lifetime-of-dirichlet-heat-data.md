# Backward lifetime of interval heat data and attainment at the critical time

Let $L,\kappa>0$ and let $S_t$ be the forward heat semigroup for $u_t=\kappa u_{xx}$ on $(0,L)$ with homogeneous Dirichlet ends. Take a present profile $f\in L^2(0,L;\mathbb R)$ and its coefficients $f_n$ in the orthonormal basis $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $n\ge1$. Call $s\ge0$ admissible if $S_sg=f$ for some earlier $L^2$ profile $g$. Set $c=\kappa\pi^2/L^2$ and interpret $-\log0=+\infty$. Then

$$
 \sup\{s:s\text{ is admissible}\}=T_f:=\liminf_{n\to\infty}\frac{-\log|f_n|}{cn^2}.
$$

Every $0\le s<T_f$ and no $s>T_f$ is admissible. At finite $T_f$, the endpoint is admissible exactly when $\sum_n e^{2cn^2T_f}|f_n|^2<\infty$. Each admissible earlier profile is unique, with coefficients $e^{cn^2s}f_n$. For $0<T_f<\infty$, as $s\uparrow T_f$ these profiles converge in norm to the endpoint profile if it exists; otherwise their norms tend to infinity. An infinite lifetime means existence at every finite look-back time, not a trace at minus infinity.

Forward evolution shifts the lifetime exactly: $T_{S_tf}=T_f+t$ for every $t\ge0$, with infinity unchanged, and attainment at a finite endpoint is preserved. For any prescribed $T>0$, the coefficients $e^{-cn^2T}/n$ and $e^{-cn^2T}$ give examples with lifetime $T$, respectively with and without an $L^2$ trace at the earliest time.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): admissibility is in the class of square-integrable profiles with Lebesgue measure. The earlier profile starts a forward semigroup solution; existence of a distributional trace or of a finite measure alone does not count.

## Proof depends on

- [Single-mode solution of the Dirichlet heat equation](../heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md): for the $n$th mode, twice differentiating the sine gives $-(n\pi/L)^2e_n$. The scalar amplitude for heat evolution therefore evolves by $e^{-cn^2t}$. On finite sine sums this is the classical Dirichlet solution; the factors are bounded by one and multiply when times add, so the formula extends by continuity to a contraction semigroup on $L^2$. Strong continuity at zero follows by convergence on finite sums and contraction. Thus $S_sg=f$ is equivalent to $e^{-cn^2s}g_n=f_n$ for every $n$.
- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the unit-interval basis by $x/L$. By completeness and Parseval the forced coefficients $g_n=e^{cn^2s}f_n$ give one and only one profile exactly when their squared sum is finite. In particular $s=0$ is always admissible, and $f_n\to0$ implies $T_f\ge0$. For $s<T_f$ choose $\delta>0$ with $s+\delta<T_f$; eventually $|f_n|\le e^{-cn^2(s+\delta)}$. After inversion the squared tail is bounded by the summable $e^{-2cn^2\delta}$. This also covers $T_f=\infty$ and vanishing coefficients. For finite $T_f$ and $s>T_f$, infinitely many nonzero coefficients satisfy $-\log|f_n|/(cn^2)<(s+T_f)/2$. The corresponding inverted terms do not even tend to zero. These two tests and admissibility at zero give the supremum formula; at the endpoint one must use the exact squared sum. As $s$ increases to a positive finite endpoint the squared norms increase to this sum by monotone convergence. If it is finite, the squared coefficient differences from the endpoint are dominated by its summable terms and tend individually to zero, giving norm convergence. Finally the transformed coefficients of $S_tf$ add $t$ to each finite logarithmic ratio and preserve infinite ones. At look-back time $T_f+t$ the inverted coefficients are exactly those at the original endpoint. In the two examples the additional logarithmic ratio is either $(\log n)/(cn^2)$ or zero, but the endpoint squared series is respectively $\sum n^{-2}$ or $\sum1$.

## Related topics

- [Instability of sine modes for the backward heat equation](../../operator-theory/compact-and-fredholm/ill-posed-equations-and-spectral-regularization/unstable-sine-modes-for-the-backward-heat-equation.md): shows loss of continuity by varying the data; the criterion here instead fixes one datum and determines existence at each earlier time.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.5)–(6.1.9), printed pp. 209–210, for the forward Dirichlet heat modes and the initial sine coefficients. The lifespan formula, the criterion and norm behavior at its endpoint, and the restart law are deductions here, not assertions of those formulas.
