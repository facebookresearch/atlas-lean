# Von Neumann stability criterion

Let $T > 0$, let $h = h(k) > 0$ be a mesh size depending on the time step $k \in (0, k_0]$, and let $\ell^2_h$ be the space of complex sequences $(v_j)_{j \in \mathbb{Z}}$ with norm $\|v\| = \bigl(h \sum_j |v_j|^2\bigr)^{1/2}$. Consider a scalar one-step finite-difference scheme

$$\sum_{\mu=-r}^{r} \beta_\mu(k)\, v^{n+1}_{j+\mu} = \sum_{\mu=-r}^{r} \alpha_\mu(k)\, v^{n}_{j+\mu}, \qquad j \in \mathbb{Z},$$

whose coefficients depend only on $k$. Let $\hat a_k(\xi) = \sum_\mu \alpha_\mu(k) e^{i\mu\xi h}$ and $\hat b_k(\xi) = \sum_\mu \beta_\mu(k) e^{i\mu\xi h}$, and assume $\hat b_k(\xi) \ne 0$ for all $\xi \in [-\pi/h, \pi/h]$. Then:

1. For each $k$ the scheme defines a bounded operator $S_k : v^n \mapsto v^{n+1}$ on $\ell^2_h$, and $\|S_k^n\| = \bigl(\max_{\xi} |g_k(\xi)|\bigr)^n$ for all $n \ge 0$, where $g_k = \hat a_k / \hat b_k$ is the *amplification factor*.

2. The scheme is stable, in the sense that there are $\tau \in (0, k_0]$ and $C$ with $\|S_k^n\| \le C$ for $0 < k < \tau$ and $0 \le nk \le T$, if and only if there are $\tau' \in (0, k_0]$ and a constant $C'$ with

    $$|g_k(\xi)| \le 1 + C' k \qquad \text{for all } k \in (0, \tau') \text{ and } \xi \in [-\pi/h, \pi/h].$$


The semidiscrete Fourier transform $\hat v(\xi) = h \sum_j e^{-ij\xi h} v_j$ is an isometry of $\ell^2_h$ onto $L^2[-\pi/h, \pi/h]$ up to the factor $2\pi$, and turns the scheme into multiplication by $g_k(\xi)$; for part 2, $(1 + C'k)^n \le e^{C'T}$, and conversely, for $k < \min(\tau, T)$, a bound $|g_k|^n \le C$ at some $n$ with $T/2 < nk \le T$ gives $|g_k| \le C^{1/n} \le C^{2k/T} = 1 + O(k)$ (with $C \ge 1$, as $n = 0$ forces). When the coefficients do not depend on $k$ apart from a fixed ratio $k/h$ or $k/h^2$, the condition reads $|g(\xi)| \le 1$.

## Depends on

- [Consistency, stability and convergence of a linear scheme](lax-richtmyer-consistency-stability-and-convergence.md)

## Proof depends on

- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 3.5, the implicit formula (3.5.20), the symbols $\hat a$, $\hat b$, the solvability assumption (3.5.26) and Theorem 3.4 with (3.5.31); Section 4.4, Lemmas 4.4.1–4.4.2 and Theorem 4.8 (the von Neumann condition (4.4.5) for scalar one-step formulas). <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 14, "Stability for ODE and von Neumann stability analysis". <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec14/>
