# A singular continuous unitary evolution that returns in operator norm

Let $H=L^2((0,1),dx;\mathbb C)$. For $x\in(0,1)$ let $d_j(x)$ be its $j$th binary digit after the point, using the terminating expansion at dyadic rationals. Set $b_j=2^{2^j}$ for $j\ge1$, and let $A$ be multiplication by $a(x)=\sum_{j\ge1} d_j(x)/b_j$. This bounded self-adjoint operator has purely singular continuous spectral type: all its scalar spectral measures are atomless and carried by a common Lebesgue-null set.

Nevertheless, for $U(t)=e^{-itA}$ and $t_n=2\pi b_n$,

$$
\|U(t_n)-I\|\le \frac{2\pi}{b_n-1},\qquad U(t_n/2)\longrightarrow 0\quad\text{in the weak operator topology}.
$$

Thus a single sequence returns *every* vector to its starting point, uniformly on the unit ball. Yet no nonzero vector has a relatively compact forward orbit. In particular every nonzero vector here has a continuous spectral measure whose Fourier transform does not tend to zero at infinity.

## Depends on

- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): the series converges uniformly, so its measurable real sum gives a bounded self-adjoint multiplication operator.
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): the spectral projection for a Borel set $E$ multiplies by $1_{\{a\in E\}}$. The spectral measure of $f$ is therefore the image of $|f(x)|^2 dx$ under $a$.

## Proof depends on

- [Spectral theorem for bounded self-adjoint operators, multiplication form](bounded-self-adjoint-spectral-multiplica.md): in this multiplication model one can read singularity and absence of atoms directly from the symbol. The tail $D_n=\sum_{j>n}b_j^{-1}$ is at most $1/[b_n(b_n-1)]$, by $b_{n+k}=b_n^{2^k}$ and the geometric series from exponent two onwards. All digit sums lie in a compact null set: for each $n$ cover them by the $2^n$ closed prefix intervals of width $D_n$, and intersect these finite unions. Their total length tends to zero. Two distinct digit sequences cannot have the same sum, because the first differing digit at $k$ separates their sums by at least $1/b_k-D_k>0$. In particular an individual value has preimage of length at most $2^{-n}$ for every $n$, proving atomlessness also for $|f|^2dx$.
- [The unitary exponential of a self-adjoint operator](../partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): functional calculus gives $U(t)$ as multiplication by $e^{-ita(x)}$. In $b_n a(x)$ the first $n$ digits contribute integers. Thus $|e^{-it_n a(x)}-1|\le 2\pi b_nD_n$, using $|e^{iu}-1|\le |u|$. At half that time the first $n-1$ terms are even integers before multiplication by $\pi$; the $n$th contributes $d_n(x)$. The multiplier of $U(t_n/2)$ differs uniformly from $r_n(x)=(-1)^{d_n(x)}$ by at most $\pi b_n D_n$.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): for every $g\in L^1(0,1)$ one has $\int g r_n\,dx\to0$. Indeed $r_n$ integrates to zero on each dyadic interval of level $m<n$. Dyadic step functions are dense in $L^1$: extend by zero and approximate by smooth functions, then use uniform continuity on $[0,1]$ to approximate the latter by step functions on dyadic partitions. The integral error is at most the $L^1$ error. Taking $g=\overline h f$ proves weak convergence on all vector pairs. Any norm-converging subsequence of $U(t_n/2)f$ would have weak limit zero while retaining norm $\|f\|$. This rules out relatively compact forward orbits for $f\ne0$. Finally $\langle f,U(t_n)f\rangle\to\|f\|^2$ by the operator-norm return; these coefficients are Fourier transforms of the scalar spectral measures.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.64)–(3.69), printed p. 113, and (3.75)–(3.77), p. 115, for scalar spectral measures and their types. Section 5.2, (5.11)–(5.14), p. 150, identifies unitary matrix coefficients with Fourier transforms; compare the uniform-in-time localization in (5.19), pp. 152–153, and Problem 5.9, p. 155, on continuous measures whose transforms need not decay. The digit multiplier, explicit return times and weak half-time limits are a construction here.
