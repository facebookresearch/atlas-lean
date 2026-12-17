# Sharp decay for alternating projections onto two parity subspaces

In $L^2(\mathbb R;\mathbb C)$ let $P_cf(x)=(f(x)+f(2c-x))/2$, the orthogonal projection onto functions even about $c$. Fix $d\ne0$ and put $T=P_dP_0$. Then $T^nf\to0$ in $L^2$ for every $f$, but $\|T^n\|_{\rm op}=1$ for every integer $n\ge1$.

If $f$ is even about zero and its Fourier transform has a continuous compactly supported representative, the exact data-dependent limit is

$$
 \lim_{n\to\infty}\sqrt n\,\|T^nf\|_2^2
 =\frac{\sqrt{\pi/2}}{|d|}\sum_{k\in\mathbb Z}\left|\widehat f\!\left(\frac{k\pi}{|d|}\right)\right|^2.
$$

Here $\widehat f$ is the unitary angular-frequency transform (kernel $e^{-ix\xi}/\sqrt{2\pi}$), and point values mean those of the continuous representative. Only finitely many samples can be nonzero. If any is nonzero, the norm times $n^{1/4}$ has a finite strictly positive limit; if all vanish, that rescaled norm tends to zero.

## Depends on

- [Even and odd projections in $L^2(\mathbb{R})$](even-and-odd-projections-on-the-real-line.md): $P_0$ selects the even part. Translation of its center gives $P_c$, since translations are unitary and carry the zero-centered even subspace to the one centered at $c$.

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): pair the angular Fourier values as $F(\xi)=(\widehat f(\xi),\widehat f(-\xi))$ for $\xi>0$. By Plancherel this identifies the space unitarily with $L^2((0,\infty);\mathbb C^2)$ (rescale cycles to angular frequency). Substituting $y=2c-x$ in the Fourier integral for Schwartz data shows $\widehat{f(2c-\cdot)}(\xi)=e^{-2ic\xi}\widehat f(-\xi)$, and both sides extend in $L^2$ by density. Thus $P_c$ acts on each pair as the line projection $v_cv_c^*$ with $v_c=(e^{-ic\xi},e^{ic\xi})/\sqrt2$.
- [Orthogonal projection onto the line of a unit vector](orthogonal-projection-onto-a-unit-vector-line.md): the inner product of $v_d$ and $v_0$ is $\cos(d\xi)$. Multiplying the rank-one matrices gives $T^n(\xi)=\cos(d\xi)^{2n-1}v_dv_0^*$. Away from the discrete lattice where $|\cos(d\xi)|=1$ this tends to zero; its norm is bounded by one. Integration against $\|F(\xi)\|^2$ and dominated convergence give strong convergence. For each fixed $n$, unit inputs whose Fourier pairs point along $v_0$ and are supported on $(0,\eta)$ make the output norm tend to one as $\eta\downarrow0$ (take the normalized indicator times $v_0$). Thus no power is a strict contraction in operator norm. For even $f$, the pairs already lie along $v_0$, giving $\|T^nf\|_2^2=\int_{\mathbb R}|\cos(d\xi)|^{4n-2}g(\xi)\,d\xi$ with $g=|\widehat f|^2$; the integral is now over the full line, counting both signs and only one cell centered at zero.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): write $D=|d|$ and partition the line into cells $|D\xi-k\pi|\le\pi/2$, ignoring shared endpoints. Compact support of $g$ leaves finitely many cells meeting its support, independent of $n$. In one such cell substitute $v=\sqrt n(D\xi-k\pi)$. After multiplying by $\sqrt n$, the integral is $1/D$ times the integral of $g(k\pi/D+v/(D\sqrt n))\cos(v/\sqrt n)^{4n-2}$ on $|v|\le\pi\sqrt n/2$. For fixed $v$, $\log\cos u=-u^2/2+o(u^2)$ at zero gives limit $g(k\pi/D)e^{-2v^2}$. On $|u|<\pi/2$, $\cos u\le e^{-u^2/2}$ by integrating $\tan u\ge u$ for $u\ge0$ and using evenness. Hence the integrand extended by zero is bounded by $\|g\|_\infty e^{-v^2}$ for all $n\ge1$. Dominated convergence and $\int_{\mathbb R}e^{-2v^2}\,dv=\sqrt{\pi/2}$ give the claimed coefficient in each cell. Summing the finite list proves the limit without any pointwise sampling assumption on general $L^2$ data.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=63), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.3: verifying the single zero-centered reflection average is a projection and finding its range and kernel is posed as an exercise in Problem 1.8, printed p. 51. The Fourier convention is (7.3), printed p. 187; proving the translation identity used in the reflected formula is posed as an exercise in Lemma 7.2, (7.5), printed p. 188. Theorem 7.5, printed p. 190, gives Plancherel unitarity. The two-center product, its strong but not norm convergence and the sampled decay constant are deductions here, not statements of those passages.
