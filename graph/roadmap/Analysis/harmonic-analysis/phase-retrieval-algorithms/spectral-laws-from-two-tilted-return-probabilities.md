# Spectral laws from two tilted return probabilities

Let $A$ be self-adjoint and let $v$ be a unit vector whose scalar energy law $\mu$ has compact support on the real line. Fix a known $h>0$. For $a=0,h$ use the normalized state $v_a=e^{aA/2}v/\|e^{aA/2}v\|$ and observe the exact real function

$$R_a(t)=|\langle v_a,e^{-itA}v_a\rangle|^2.$$

Neither the phases of the amplitudes nor the normalization of the tilted state are supplied. The two probabilities determine $\mu$ up to **translation in energy**, and every translate gives the same records. This concerns the state law, not the spectrum invisible to the state. A known negative tilt works by interchanging the two records, using the positive reverse tilt and then undoing it. Exact observations on any nonempty open time interval for each record suffice; the intervals need not agree.

There is also a sharp uniform sampling statement. If the support width is at most a known $W$ and samples of both probabilities are taken at all $t=n\Delta$, $n\ge0$, $\Delta>0$, they determine every law in this class up to translation **if and only if $W\Delta\le\pi$**. The endpoint is included even if the extremal energies are atoms. One continuous untilted record alone can have partners not related by either translation or reflection.

Here is the reconstruction for full records. For $a=0,h$ let $\gamma_a$ be the probability measure whose characteristic function is $R_a$, and put $D_a(x)=\frac{d}{dx}\log\int e^{xg}\,d\gamma_a(g)$. If $K(x)=\log\int e^{xE}\,d\mu(E)$ and $b=\max\operatorname{supp}\mu$, then for every real $x$,

$$ b-K'(x)=\sum_{j=0}^\infty\big[D_h(h+x+2jh)-D_0(x+2jh)\big].$$

All summands are nonnegative. This determines the law in energy coordinates measured relative to its top. The range tests, truncation bound and counterexamples below specify the scope of this inversion.

## Depends on

- [Scalar spectral measure of a vector](../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): restrict $A$ to the spectral subspace for the compact band supporting $v$. There the generator is bounded and functional calculus gives the scalar integrals, including those for the exponential tilt. The law in $v_a$ is $d\mu_a(E)=e^{aE-K(a)}d\mu(E)$. In particular translating by a constant multiplies each complex return amplitude by a phase, and the additional scalar factor in the tilt disappears under normalization. Conversely every compact law can be realized using multiplication by energy on its $L^2$ space and the constant unit vector.

## Proof depends on

- [Hausdorff positivity criterion](../integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md): first identify the two gap laws. For independent energies $E,E'$ drawn from $\mu_a$, the characteristic function of $E-E'$ is the product of the amplitude and its conjugate, so $\gamma_a$ is that gap law. It is symmetric and compactly supported. Its Fourier transform on the real line determines it uniquely (for example, first convolve with Gaussians and invert, then take the weak limit). The transform extends to an entire function by compact support, so values on the specified time interval suffice by analytic uniqueness. This continuation is for the gap transform itself, not for a choice of complex amplitude. In either tilt the right support endpoint of the gap equals the width of $\mu$: each neighborhood of the difference of the two extremes has positive probability by independence and the definition of support.

The log moment generating function of the gap law is $K(a+x)+K(a-x)-2K(a)$. Thus $D_a(x)=K'(a+x)-K'(a-x)$, and one summand at argument $s=x+2jh$ is exactly $K'(s+2h)-K'(s)$. Its sign follows since $K''$ is the variance of energy in the normalized tilt and hence nonnegative. The finite sum through $j=N-1$ is $K'(x+2Nh)-K'(x)$. As $z\to+\infty$, the tilted mean $K'(z)$ tends to $b$: for any $\delta>0$, the tilted probability below $b-\delta$ is at most $e^{-z\delta/2}/\mu((b-\delta/2,b])$, and the band is bounded. This proves the series. Convergence is uniform on each compact $x$-interval because the truncation error $b-K'(x+2Nh)$ decreases in $x$ and tends to zero even at the interval's left endpoint.

**Range and inversion.** For proposed full records require that each be the characteristic function of a symmetric compact probability $\gamma_a$. This can be tested by positive definiteness, continuity and value one at zero, followed by Fourier inversion of the resulting measure and a support check. Require their support widths measured from zero, $w=\max\operatorname{supp}\gamma_0=\max\operatorname{supp}\gamma_h$, to agree. If $w=0$, both records must equal one, and precisely the point masses work. Otherwise form the displayed series from the two recovered gap laws. Require nonnegative summands and a locally uniformly convergent sum $G(x)$ on the real line. Then $M(x)=\exp(-\int_0^x G(u)du)$ must be the moment generating function of $E-b$, since $K(0)=0$. To build the law using only the data, let $m_j=M(j)$ for integers $j\ge0$, put $l=e^{-w}$ and set

$$c_n=(1-l)^{-n}\sum_{j=0}^n\binom nj(-l)^{n-j}m_j.$$

For a true law these are moments of $Y=(e^{E-b}-l)/(1-l)$ on $[0,1]$. Require $c_0=1$ and $\sum_{j=0}^k(-1)^j\binom kj c_{n+j}\ge0$ for all $n,k\ge0$. The one-dimensional Hausdorff positivity test then produces a probability on $[0,1]$, unique by uniform polynomial approximation. Push it forward by $y\mapsto\log(l+(1-l)y)$ to obtain a candidate law on $[-w,0]$. Require both endpoints to be in its support and check that its normalized return probabilities in both tilts agree with the input records. This final forward check is necessary as a consistency test for arbitrary functions, rather than just a moment fit. If all tests pass, the constructed law and its translates work and there are no others by the telescope. For interval-only data use the unique entire continuations if they exist and apply the same test. No numerical stability of analytic continuation is asserted.

**Truncation.** If $\mu(\{b\})=p>0$ and all other energies are at most $b-g$ for some $g>0$, the error after $N$ summands at $x$ satisfies

$$0\le b-K'(z)\le w(1-p)e^{-gz}/p,\qquad z=x+2Nh\ge0.$$

This is the ratio of $\int(b-E)e^{z(E-b)}d\mu$ to $\int e^{z(E-b)}d\mu$, whose denominator is at least $p$. No truncation rate tending to zero holds uniformly for all laws of fixed positive width $w$ alone, even at $x=0$: for each fixed $N$ take masses $1-p,p$ at $0,w$ with $p$ tending to zero. Their tilted means at $2Nh$ tend to zero, so truncation errors approach $w$.

**Uniform sampling.** Put $P=2\pi/\Delta$. Each sampled characteristic function gives all Fourier coefficients of the corresponding gap law wrapped modulo $P$; the negative coefficients follow by symmetry. These coefficients determine the measure on the circle because trigonometric polynomials are uniformly dense in continuous functions there. If $W<P/2$ the gap support $[-W,W]$ embeds injectively in that circle. If $W=P/2$ only $-W$ and $W$ coincide; symmetry forces the two endpoint atoms to have equal masses, each half the wrapped mass there. Thus each gap law is recovered and the full-record inversion applies. For a range test with sampled input, require each wrapped sequence to represent a circle probability (equivalently positive semidefiniteness of all its finite Toeplitz matrices and zeroth coefficient one), real symmetric coefficients, and support in the wrapped interval. Unwrap as above, then apply the full test and the width bound.

If $W>P/2$, choose $d\in(0,P/2)$ sufficiently close to $P/2$ that $P-d\le W$. Compare the two laws on $\{0,d\}$ and $\{0,P-d\}$ with the **same** ratio of upper to lower mass $e^{-hP/2}$. For a pair of sites at separation $a$ and upper mass $p$ the untilted return is $1-2p(1-p)(1-\cos(at))$. The two cosines are equal at the sample times. After tilt, the log odds at the upper site are $-hP/2+hd$ and $-hP/2+h(P-d)$, which are negatives of one another. Thus the two new upper masses sum to one, leaving the factor $p(1-p)$ identical. Both sampled records agree at every step, yet the widths differ. This proves sharpness for the two-tilt experiment itself.

Finally, for the one-record counterexample place weights $(1,2,3,6)/12$ and $(3,6,1,2)/12$ at $(0,1,3,4)$. At $z=e^{it}$ their transforms are $(1+2z)(1+3z^3)/12$ and $(1+2z)(3+z^3)/12$. The moduli are equal since the second factors are reversed on the unit circle. Their equal ordered supports allow no nonzero translation and reflection about the midpoint reverses the first weight list to $(6,3,2,1)/12$, not the second. These are genuine distinct partners for the untilted probability, not just the unavoidable energy shift.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral integral and vector-state identities; §5.1, Theorem 5.1(i), printed pp. 145–146, for the unitary evolution. The two normalized observations, telescoping reconstruction, range and truncation tests, sampling threshold and examples are deductions here.
