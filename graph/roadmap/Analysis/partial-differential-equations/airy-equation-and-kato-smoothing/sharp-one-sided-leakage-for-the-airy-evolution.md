# Sharp one-sided leakage for the Airy evolution

Let $U(t)$ be the unitary evolution on $L^2(\mathbb R)$ for $u_t=u_{xxx}$ and $t>0$. Extend a datum on $[0,\infty)$ by zero, evolve it, and observe the result on $(-\infty,-d]$, $d>0$. Denote this operator between the two half-line $L^2$ spaces by $T_{t,d}$. Put $\ell=(3t)^{1/3}$ and $D=d/\ell$. Its sharp leakage, measured as an operator norm, satisfies

$$
 \|T_{t,d}\|=\frac{e^{-2D^{3/2}/3}}{4\sqrt\pi\,D^{3/4}}\big(1+O(D^{-3/2})\big)\qquad(D\to\infty).
$$

The implied constant is absolute for $D\ge1$. This is a bound on the **norm ratio**; the supremal fraction of squared $L^2$ mass observed is its square. The direction matters: for the stated sign the decaying tail is to the left of the initial support.

More precisely use the unitary coordinates $f\mapsto\sqrt\ell\, f(\ell y)$ on the input and $u\mapsto\sqrt\ell\,u(-d-\ell x)$ on the output, with $x,y\ge0$. Call the resulting operator $H_D$. On each copy of $L^2(0,\infty)$ set $(W_D h)(X)=D^{-1/4}h(X/\sqrt D)$, and set $g(X)=e^{-X}$. Then

$$
 \left\|2\sqrt\pi\, D^{3/4}e^{2D^{3/2}/3}W_DH_DW_D^{-1}-g\langle g,\cdot\rangle\right\|_{\rm HS}\le C D^{-3/2},
$$

with an absolute $C$ and inner product linear in the second argument. The limiting kernel is $e^{-X-Y}$: the relevant physical spatial scale on either side is $\ell/\sqrt D$.

## Depends on

- [Fourier solution of the Airy equation](airy-solution.md): use the angular-frequency Fourier convention with forward phase $e^{-ix\xi}$. The linked equation has the opposite sign; using its time $-t$ gives the multiplier $e^{-it\xi^3}$ for $u_t=u_{xxx}$. This also follows because $(i\xi)^3=-i\xi^3$.
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): the modulus-one multiplier defines a unitary on the full $L^2$ space by Plancherel (rescale the frequency to angular units). Extension by zero is isometric and restriction is contractive. The displayed changes of length coordinates are isometries onto the half-line space by substitution.

## Proof depends on

- [Cauchy–Goursat theorem for rectangles](../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md): define the oscillatory kernel $A(z)=(2\pi)^{-1}\lim_{R\to\infty}\int_{-R}^R e^{i(k^3/3+zk)}dk$ for real $z\ge0$. Its normalization is the inverse Fourier kernel for the multiplier, not an arbitrary multiple of a solution of the Airy ODE. For any fixed $a>0$, shift the truncated contour up to $k=v+ia$. The integrand is entire, and on a vertical side $k=\pm R+ib$, $0\le b\le a$, its modulus is $e^{-bR^2+b^3/3-zb}\le e^{-b(R^2-a^2/3)}$. Each side integral tends to zero uniformly in $z\ge0$. The shifted line has the Gaussian factor $e^{-av^2+a^3/3-za}$. Thus the oscillatory limit exists, uniformly on compact positive arguments, and equals the absolutely convergent shifted integral.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): for a smooth compactly supported input inside the positive half-line, truncate the inverse Fourier integral on $|\xi|\le R/\ell$. After inserting its forward Fourier integral interchange the finite integrations. With physical coordinates $x_{\rm out}\le-d$ and $y_{\rm in}\ge0$, substitute $k=-\ell\xi$: the phase becomes $i(k^3/3+zk)$ with $z=(y_{\rm in}-x_{\rm out})/\ell\ge D$. The just-proved contour limit gives the physical kernel $\ell^{-1}A(z)$, since the input has compact support. The original truncated inversion converges to the evolution by the rapid decay of the transform of the test function (repeated integration by parts). In the stated unitary coordinates the factors of $\ell$ cancel, yielding $H_D(x,y)=A(D+x+y)$.
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md): the kernel after applying $W_D$ on both copies is $D^{-1/2}A(D+(X+Y)/\sqrt D)$. Put $r=X+Y$. Shift to $a=\sqrt D$ and substitute $v=D^{-1/4}u$ in the shifted integral. Taking its real part by symmetry gives the following **exact** kernel for the normalized operator in the Hilbert–Schmidt estimate:

$$
 e^{-r}\frac1{\sqrt\pi}\int_{\mathbb R}e^{-u^2}\cos\!\left(D^{-3/4}(u^3/3+ru)\right)du.
$$

Indeed the constant real exponent is $a^3/3-(D+r/\sqrt D)a=-2D^{3/2}/3-r$ and the linear imaginary coefficient before the rescaling is $D+r/\sqrt D-a^2=r/\sqrt D$. The Gaussian integral is $\sqrt\pi$. From $|1-\cos h|\le h^2/2$, the difference from $e^{-r}$ is bounded by $D^{-3/2}e^{-r}(5/48+r/4+r^2/4)$. For the constants, the normalized even Gaussian moments of orders $2,4,6$ are $1/2,3/4,15/8$, obtained successively by integration by parts.
- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): the exact normalized kernel is bounded by $e^{-X-Y}$ and hence square integrable for each $D>0$. For a kernel of the form $h(X+Y)$ the squared integral over the quadrant is $\int_0^\infty r|h(r)|^2dr$, by slicing. Thus the difference estimate gives the claimed Hilbert–Schmidt error with $C^2=\int_0^\infty r e^{-2r}(5/48+r/4+r^2/4)^2dr<\infty$, independent of $t,d$. Operator norm is at most Hilbert–Schmidt norm, whereas $g\langle g,\cdot\rangle$ has norm $\|g\|_2^2=1/2$, attained on $g/\|g\|_2$. The reverse triangle inequality for norms now gives the sharp leading coefficient and the relative remainder, not merely an upper estimate.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): the test-input kernel computation therefore extends to the full half-line: both the restricted propagation and the integral operator are bounded. Smooth functions compactly supported inside $(0,\infty)$ are dense there. For instance truncate a datum to $[\epsilon,R]$, extend by zero to the line and approximate in $L^2$ by smooth compactly supported functions.
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md): choose a smooth cutoff supported in $(0,\infty)$ and equal to one on $[\epsilon,R]$ (a smooth plateau on a slightly larger interval). Multiplying the smooth approximants by this fixed cutoff preserves convergence to the truncated datum. Let the truncation error tend to zero. Thus the norm calculation is for unrestricted square-integrable initial data on the stated half-line.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.2, (3.B.6), printed p. 117, for the sign of the linear evolution and its cubic similarity scaling; §5.3.7, printed p. 204, for the cubic-phase Airy integral up to a scalar. The normalized half-line kernel, the contour and boundary-layer estimates, the rank-one limit and the sharp leakage constant are deductions here.
