# Two-point observation of periodic Schrödinger evolution

For the free equation $i u_t=-u_{xx}$ on the circle of length $2\pi$, observe the **complex amplitudes** at $x=0$ and $x=\delta$ for one full time period $0\le t\le2\pi$. Use probability measure $dx/(2\pi)$ in space and $dt/(2\pi)$ in time. Write the initial datum as $f=\sum_{k\in\mathbb Z}a_ke^{ikx}\in L^2$ and put $\alpha=\delta/\pi$. For polynomials define $J_\delta(f)$ as the time integral of $|u(t,0)|^2+|u(t,\delta)|^2$ with the normalized measure. The two time traces extend continuously in $L^2$ to all initial data; $J_\delta$ is the squared norm of this observation, not a choice of point values for an arbitrary spatial $L^2$ representative.

For each $n\ge1$ the observation Gramian of the pair $(a_n,a_{-n})$ has eigenvalues $2\pm 2|\cos(n\delta)|$. The constant spatial mode has weight $2$. For $s\ge0$ define $\|f\|_{H^{-s}}^2=\sum_k(1+k^2)^{-s}|a_k|^2$. The largest constant in $J_\delta(f)\ge c_s\|f\|_{H^{-s}}^2$ is

$$
 c_s=\min\left\{2,\inf_{n\ge1}(1+n^2)^s\big(2-2|\cos(n\delta)|\big)\right\}.
$$

It is positive exactly when $\inf_{n\ge1} n^s\operatorname{dist}(n\alpha,\mathbb Z)>0$. Observation determines $f$ uniquely exactly for irrational $\alpha$, but **no separation** gives a positive $c_0$. In fact no placement has $c_s>0$ for $s<1$. The loss of one derivative is achievable: $\alpha=(\sqrt5-1)/2$ gives $c_1>0$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the input is a spatial $L^2$ class. The output consists of two temporal $L^2$ classes with the sum of their squared norms, using labeled sensors. Translation permits putting the first sensor at zero.
- [Observability Gramian of a time-varying linear system](observability-gramian-time-varying.md): on each finite frequency block the Gramian is the positive form given by the squared norm of the output. For the two complex coefficients its matrix is the conjugate transpose of the observation matrix times that matrix.

## Proof depends on

- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): for finite data, differentiation shows $u(t,x)=\sum_k a_k e^{ikx-ik^2t}$. The times have period $2\pi$. Orthogonality in time separates the distinct integers $-n^2$ but not $n$ from $-n$. The Fourier coefficient at $-n^2$ of the two traces is the column $(a_n+a_{-n},e^{in\delta}a_n+e^{-in\delta}a_{-n})$ for $n\ge1$. At frequency zero it is $(a_0,a_0)$. Parseval says that $J_\delta$ is exactly the sum of the squared lengths of these columns.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): each two-row block takes the coefficient column $a=(a_n,a_{-n})$ to $M_na$ with rows $(1,1)$ and $(e^{in\delta},e^{-in\delta})$. Each row gives squared amplitude at most $2\|a\|^2$. Hence $J_\delta(f)\le4\|f\|_2^2$. Fourier truncations are dense by spatial Parseval (the squared error is the tail of the coefficient squares), so the two-trace map extends uniquely, and the block identity passes to all data. The diagonal entries of $M_n^*M_n$ are both $2$, and its upper right entry is $1+e^{-2in\delta}$. The characteristic equation is $(2-\lambda)^2=|1+e^{-2in\delta}|^2$, giving the stated eigenvalues. On each block the ratio of observation energy to squared $H^{-s}$ norm is at least $(1+n^2)^s$ times the smaller eigenvalue, attained by a unit eigenvector. Using only that block, or only the constant mode, proves the claimed infimum is sharp whether or not some $n$ realizes it.
- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md): zero output forces every block output to vanish. If $\alpha$ is irrational, $n\delta\notin\pi\mathbb Z$ for all $n\ge1$, hence every block is invertible and every coefficient vanishes; Fourier uniqueness gives $f=0$. If $\alpha=p/q$ in lowest terms, already $f(x)=\sin(qx)$ gives zero output and is nonzero. For the quantitative bound let $d_n=\operatorname{dist}(n\alpha,\mathbb Z)\in[0,1/2]$. Then $2-2|\cos(n\delta)|=4\sin^2(\pi d_n/2)$. Concavity of sine and its tangent bound give $2y/\pi\le\sin y\le y$ on $[0,\pi/2]$, so the eigenvalue is between $4d_n^2$ and $\pi^2d_n^2$. For $n\ge1$, $n^{2s}\le(1+n^2)^s\le 2^s n^{2s}$. The positivity criterion follows in both directions.

For any $N\ge1$, put the $N+1$ fractional parts of $j\alpha$ ($0\le j\le N$) into $N$ equal half-open intervals of $[0,1)$. Two lie in the same interval, so their index difference $1\le n\le N$ has $d_n\le1/N$. For $0\le s<1$ this gives $n^s d_n\le N^{s-1}$, ruling out a positive lower bound regardless of rationality. Thus irrationality gives injectivity but not stable recovery in the initial $L^2$ norm.

Finally take $\alpha=(\sqrt5-1)/2$, its conjugate $\beta=(-1-\sqrt5)/2$, and $m$ an integer nearest to $n\alpha$. Then $(m-n\alpha)(m-n\beta)=m^2+mn-n^2$ is a nonzero integer (the roots are irrational), and $|m-n\beta|\le\sqrt5\,n+1/2$. Hence $n d_n\ge n/(\sqrt5\,n+1/2)\ge1/(\sqrt5+1/2)>0$. This proves the claimed attainable endpoint for the derivative loss; it does not assert optimization of the positive constant among sensor placements.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22) and Remark 4.5.1(b), printed p. 162, for the complex periodic Fourier coefficients, Parseval and the paired nonzero spatial modes. The time traces, Gramian eigenvalues, sharp lower constant, injectivity and derivative-loss criterion with its golden-ratio example are deductions here.
