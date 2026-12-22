# Two far-field intensity coefficients recover a compactly supported Schrödinger datum on the line

Let $f\in L^2(\mathbb R;\mathbb C)$ have compact support. Let $u(t,x)=(e^{it\partial_x^2}f)(x)$, using its continuous kernel representative for $t>0$. Write $F(\xi)=(2\pi)^{-1/2}\int e^{-i\xi y}f(y)\,dy$, and define $I_t(\xi)=2t|u(t,2t\xi)|^2$. Then

$$
 A(\xi)=\lim_{t\to\infty} I_t(\xi)=|F(\xi)|^2,\qquad B(\xi)=\lim_{t\to\infty}t\big(I_t(\xi)-A(\xi)\big)=\tfrac12 J'(\xi),\quad J=\operatorname{Im}(\overline F F').
$$

Both limits are uniform on the whole real frequency axis. In fact, putting $M_k=(2\pi)^{-1/2}\int |y|^k |f(y)|\,dy$,

$$
 \sup_{\xi\in\mathbb R}\left|I_t(\xi)-A(\xi)-\frac{B(\xi)}{t}\right|\le \frac{M_0M_4+M_2^2}{16t^2}\qquad(t>0).
$$

Knowing $A$ and $B$ on any nonempty open real interval determines $f$ up to multiplication by one constant of modulus one. In particular, zeros of $F$ do not introduce independent phase choices on separate components. This is uniqueness for exact limiting data, not recovery from two finite-time snapshots or a stability estimate.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md): global phase is unavoidable: multiplying the initial state by a unimodular constant does not change any intensity. The two measured profiles are the leading and first subleading terms of the rescaled intensity.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): compact support means vanishing almost everywhere outside a compact interval. Cauchy–Schwarz on that interval gives $M_k<\infty$ for every nonnegative integer $k$, without differentiability of $f$.

## Proof depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md): for the free kernel $(4\pi it)^{-1/2}e^{i(x-y)^2/(4t)}$ one can separate the quadratic phase at $x=2t\xi$. This gives $u(t,2t\xi)=(2it)^{-1/2}e^{it\xi^2}F_t(\xi)$, where $F_t$ is the angular Fourier transform of $e^{iy^2/(4t)}f(y)$. In particular $I_t=|F_t|^2$. The kernel integral is absolutely convergent and continuous in $x$ since $f\in L^1$.
- [Standard Friedrichs mollifier on Euclidean space](../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): to pass from the smooth kernel formula to these data, convolve $f$ with smooth compactly supported mass-one mollifiers at scales $\epsilon\le1$. These approximations have supports in one compact interval and converge in $L^2$: on the Fourier side the convolution multipliers $\int\phi(y)e^{-i\epsilon y\xi}dy$ tend pointwise to one and are bounded by one, so apply Plancherel and dominated convergence. Fixed support gives $L^1$ convergence as well. At each fixed $t>0$ the free evolutions converge in $L^2$ by unitarity, and their kernel integrals converge uniformly in $x$ by the $L^1$ bound. The two limits agree locally in $L^2$, giving the asserted representative.
- [Derivative of the Fourier–Laplace transform](../fourier-transform/fourier-laplace-transform/has-deriv-at-fourier-laplace.md): with the angular convention $F^{\prime\prime}$ is the transform of $-y^2 f$, by differentiating twice. For real $v$, $|e^{iv}-1|\le |v|$ and $|e^{iv}-1-iv|\le v^2/2$, by one and two integrations of the exponential derivative. Thus $D=F_t-F$ satisfies $|D|\le M_2/(4t)$ and $|D+iF^{\prime\prime}/(4t)|\le M_4/(32t^2)$, since $|e^{-i\xi y}|=1$ for every real $\xi$. Expanding $|F+D|^2$ gives the linear term $\operatorname{Im}(\overline F F^{\prime\prime})/(2t)=J^\prime/(2t)$ and error bounded by $2M_0M_4/(32t^2)+M_2^2/(16t^2)$. Also $|B|\le M_0M_2/2$, so both asserted uniform limits follow.
- [The Fourier–Laplace transform of an integrable compactly supported function is entire](../fourier-transform/fourier-laplace-transform/differentiable-fourier-laplace.md): $F$ extends to an entire function by compact support. Write $F^\#(z)=\overline{F(\bar z)}$, which is entire by conjugating its Taylor coefficients. On the real axis $A$ is the restriction of $F^\# F$ and $B$ that of $(F^\# F^{\prime\prime}-F(F^\#)^{\prime\prime})/(4i)$. Thus both coefficients, not merely the amplitude $F$, admit entire continuation.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): two candidate data with equal profiles on the interval have equal $A,B$ on all of $\mathbb R$ by the identity theorem for their entire extensions. To fix the constant of integration in $J^\prime=2B$, note that $F\in L^2$ and $|F^\prime|\le M_1$. Thus $F\to0$ at either infinity: otherwise uniform continuity would produce disjoint intervals of fixed positive length on which $|F|$ exceeds a fixed positive threshold, contradicting square integrability. Consequently $J\to0$ as well, and $J(\xi)=2\lim_{b\to-\infty}\int_b^\xi B(s)\,ds$. Where $A>0$ the logarithmic derivative is $F^\prime/F=(A^\prime/2+iJ)/A$. If $A$ is not identically zero, take any open subinterval where it is positive. Two candidates have the same logarithmic derivative there, so their ratio is constant there and has modulus one. The identity theorem applied to their difference after that constant phase adjustment extends equality across all zeros and to the whole plane.
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): Plancherel, after rescaling the frequency variable by $2\pi$, gives the angular transform isometry used above. It carries equality up to phase of the transforms back to equality up to that same phase in $L^2$. If $A$ vanishes identically, the only datum is zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=211), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.4, (7.41)–(7.43), printed pp. 199–200, for the free propagator kernel and its exact chirped Fourier factorization. Differentiating the Fourier transform when the first weighted input is integrable is posed as an exercise in Problem 7.3, printed p. 194, used twice here. The uniform two-term intensity estimate, continuation from an interval and recovery of one common phase are deductions here.
