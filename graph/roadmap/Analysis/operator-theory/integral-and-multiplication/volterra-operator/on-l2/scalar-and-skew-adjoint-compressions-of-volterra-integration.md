# Skew-adjoint compressions of Volterra integration

Let $V$ be Volterra integration on $H=L^2((0,1);\mathbb C)$, with ordinary Lebesgue measure. Fix $k\ge1$. Call a complex $k\times k$ matrix $B$ realizable if there is an isometry $W:\mathbb C^k\to H$ such that $W^*VW=B$. This is a **compression**, not a restriction to an invariant subspace.

Suppose $B^*=-B$. List the strictly positive eigenvalues of the Hermitian matrix $-iB$ as $p_1\ge\cdots\ge p_l>0$, and its strictly negative eigenvalues as $-q_1,\ldots,-q_r$ with $q_1\ge\cdots\ge q_r>0$, counting multiplicities. The remaining eigenvalues are zero. Then $B$ is realizable **if and only if**

$$
 p_j\le\frac1{2\pi j}\quad(1\le j\le l),\qquad q_j\le\frac1{2\pi j}\quad(1\le j\le r).
$$

The two lists are tested separately; there is no further restriction on the number of zero entries. Every realizing subspace for a skew-adjoint target lies in the zero-mean hyperplane. Conversely, one can realize every admissible target by trigonometric polynomials there, using at most two Fourier modes per target eigenvector.

In particular, for $k\ge2$ the complete set of complex numbers $z$ for which $zI_k$ is realizable is

$$
 \left\{it:t\in\mathbb R,\ |t|\le\frac{1}{2\pi k}\right\}.
$$

Both endpoints are included. At $k=1$ the criterion above still tests purely imaginary targets, but we make no assertion that the full numerical range lies on the imaginary axis.

## Depends on

- [Singular system of Volterra integration on an interval](singular-system-on-an-interval.md): we use $(Vf)(x)=\int_0^x f(t)\,dt$ on the unit interval. This is bounded: Cauchy–Schwarz gives $|Vf(x)|^2\le x\int_0^x|f(t)|^2dt$. The eigenvalues entering the test are not the singular values of $V$.
- [Compression of an operator to a subspace](../../../eigenvalue-inequalities/cauchy-interlacing-theorem/compression.md): if $S=\operatorname{ran}W$, the operator $W^*VW$ represents $P_S V|_S$ in the orthonormal coordinates supplied by $W$. With inner product linear in the second argument, its matrix elements are $\langle We_j,VWe_h\rangle$. Thus reproducing just the diagonal expectations would not suffice; the off-diagonal entries matter as well.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): integrating over the triangle $0<t<x<1$ and swapping the order gives $(V^*f)(x)=\int_x^1 f(t)dt$. The absolute integral in the adjoint pairing is at most $\|f\|_1\|g\|_1\le\|f\|_2\|g\|_2$: on this unit interval, Cauchy–Schwarz against $\mathbf1$ gives $\|h\|_1\le\|h\|_2$. Thus Fubini applies. Therefore $V+V^*=\mathbf1\langle\mathbf1,\cdot\rangle$, where $\mathbf1$ is the constant unit vector. For any isometry $W$ the sum of the compression and its adjoint equals $(W^*\mathbf1)\langle W^*\mathbf1,\cdot\rangle$. This vanishes exactly when $W^*\mathbf1=0$, or equivalently when $S\subset H_0=\mathbf1^\perp$. In particular, if the compression is $zI_k$, the rank of $(z+\bar z)I_k$ is at most one. For $k\ge2$ this forces $\operatorname{Re}z=0$; that inference is not available when $k=1$.
- [Fourier series of a square-integrable function converge in L²](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): the functions $e_n(x)=e^{2\pi i n x}$ for $n\in\mathbb Z$ form an orthonormal basis on the unit interval (endpoint values are immaterial in $L^2$). Omitting $e_0$ gives a basis of $H_0$. For $n\ne0$ direct integration gives $Ve_n=(e_n-\mathbf1)/(2\pi i n)$. If $P_0$ projects onto $H_0$, then $D=-iP_0 V|_{H_0}$ is diagonal in this basis with real entries

$$
 D e_n=-\frac{1}{2\pi n}e_n.
$$

The basis computation identifies the whole bounded operator by density. In particular $D$ is self-adjoint, with positive modes $e_{-j}$ of value $\alpha_j=1/(2\pi j)$ and negative modes $e_j$ of value $-\alpha_j$ for $j\ge1$. For $W$ into $H_0$ the relation $W^*V W=B$ is now exactly $W^*D W=-iB$. Projection away from the constant is essential; $V$ itself does not preserve $H_0$.
- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): for necessity suppose $W^*D W=-iB$. The images of orthonormal eigenvectors for the first $j$ positive eigenvalues span a $j$-dimensional space on which every unit vector has $D$-expectation at least $p_j$. It contains a unit vector orthogonal to $e_{-1},\ldots,e_{-(j-1)}$, since these are only $j-1$ linear conditions. Its expectation is a weighted sum of the remaining Fourier entries with nonnegative squared coefficient weights summing to one, so it is at most $\alpha_j$. This proves $p_j\le\alpha_j$. Apply the same argument to $-D$ using the modes $e_1,\ldots,e_{j-1}$ to prove $q_j\le\alpha_j$. Neither argument presumes invariance of the realizing space.
- [Spectral theorem for compact normal operators](../../../spectral-theory/compact-normal-hilbert-basis.md): for sufficiency, diagonalize the finite-dimensional Hermitian matrix $-iB$ in an orthonormal eigenbasis. Reserve the modes $e_{-j}$ for its $l$ positive eigenvalues and $e_j$ for its $r$ negative eigenvalues, in the orders in the statement. For $p_j$ pair its reserved $e_{-j}$ with a fresh negative mode $e_h$, $h>r$. Use the unit vector

$$
 w_j=\sqrt{s_j}\,e_{-j}+\sqrt{1-s_j}\,e_h,\qquad s_j=\frac{p_j+\alpha_h}{\alpha_j+\alpha_h}.
$$

The bound puts $s_j$ in $[0,1]$, and the expectation $s_j\alpha_j-(1-s_j)\alpha_h$ equals $p_j$. If $p_j=\alpha_j$ only the reserved mode is needed. For $-q_j$, use the reserved $e_j$ and a fresh positive mode $e_{-h}$ with $h>l$, weighting $e_j$ by the squared coefficient $(q_j+\alpha_h)/(\alpha_j+\alpha_h)$. This gives expectation $-q_j$ and works at equality as well. For each zero eigenvalue choose $(e_h+e_{-h})/\sqrt2$ with both modes unused; its two expectations cancel. There are only finitely many requested vectors and infinitely many modes of either sign, so at each step choose tail modes disjoint from every reserved and previously used mode. This also handles empty positive or negative lists and arbitrary repeated eigenvalues.

The vectors are orthonormal and have zero off-diagonal $D$-matrix entries because their Fourier supports are disjoint and $D$ is diagonal. Sending the chosen eigenbasis to these vectors gives an isometry whose $D$-compression is exactly $-iB$ in the original coordinates, so the $V$-compression is $B$. Finally a purely imaginary scalar $itI_k$ gives $k$ equal positive entries if $t>0$, or $k$ equal absolute negative entries if $t<0$. The most restrictive bound is $|t|\le\alpha_k$. The all-zero target is already covered by the paired zero modes, and the rank argument above excludes all other scalars for $k\ge2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=59), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.2, (1.23), printed p. 47, for the normalized Fourier basis on an interval of length $2π$; proving that these exponentials form an orthonormal basis is posed as an exercise in Problem 1.21, printed p. 60. Rescaling gives the period-one basis used here. The finite-measure norm comparison used here with exponents $1$ and $2$ is posed as an exercise in Problem 0.36, printed p. 37. The zero-mean reduction, the two signed bounds, the compression constructions and the higher-rank scalar segment are deductions here.
