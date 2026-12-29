# Best approximation by integer translates of one function

For $f,g\in L^2(\mathbb R;\mathbb C)$ let $V_f$ be the closed linear span of $f(\cdot-k)$, $k\in\mathbb Z$. Use the unitary Fourier transform in cycles per unit. At $0\le\theta<1$ set

$$
 W(\theta)=\sum_{j\in\mathbb Z}|\widehat f(\theta+j)|^2,\qquad C(\theta)=\sum_{j\in\mathbb Z}\overline{\widehat f(\theta+j)}\,\widehat g(\theta+j).
$$

Define $m=C/W$ on $W>0$ and $m=0$ on $W=0$. The unique nearest point $h$ to $g$ in $V_f$ has Fourier transform $\widehat h(\theta+j)=m(\theta)\widehat f(\theta+j)$ almost everywhere, for every $j\in\mathbb Z$. The exact squared error is

$$
 \operatorname{dist}(g,V_f)^2=\|g\|_2^2-\int_{\{0\le\theta<1:\ W(\theta)>0\}}\frac{|C(\theta)|^2}{W(\theta)}\,d\theta.
$$

For example, if $\widehat f=\mathbf1_{[0,2)}$ and $\widehat g=\mathbf1_{[0,1)}$, then the nearest point is $f/2$ and the squared error is $1/2$: an integer shift cannot act differently on the two frequency intervals.

## Depends on

- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): the unitary $L^2$ Fourier transform in cycles per unit, there with $E=\mathbb R$ and $F=\mathbb C$.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): all statements are about Lebesgue $L^2$ classes. Different representatives may be used in the sums because a countable union of translated null sets is null.
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): $V_f$ is closed in a Hilbert space; its orthogonal projection gives the nearest point, since adding a vector in $V_f$ to the perpendicular residual adds its squared norm to the squared distance.

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): partition the frequency line into intervals $[j,j+1)$. The integrals of $W$ and of the analogous sum for $g$ are $\|f\|_2^2$ and $\|g\|_2^2$. Thus the two sequences at almost every $\theta$ lie in $\ell^2$, the sum for $C$ is absolutely convergent by Cauchy–Schwarz, and $|C|^2/W\le\sum_j|\widehat g(\theta+j)|^2$ where $W>0$.
- [Time-shift rule for the Fourier transform](../../control-theory/transfer-functions-and-feedback/signals-and-linear-systems/fourier-shift.md): for integrable square-integrable $f$, substituting $y=x-k$ in the Fourier integral for $f(\cdot-k)$ gives $e^{-2\pi i k\xi}\widehat f(\xi)$. At $\xi=\theta+j$ this factor is $e^{-2\pi i k\theta}$ because $k,j\in\mathbb Z$. The rule extends from integrable square-integrable data to $L^2$ by truncation and unitarity. Finite combinations thus multiply by trigonometric polynomials in $\theta$. The map $v\mapsto v(\theta)\widehat f(\theta+j)$ is an isometry from $L^2([0,1),W\,d\theta)$ to its closed image in Fourier space.
- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md): to see the polynomials are dense in the weighted space, take $v$ orthogonal to all characters. Then $k=vW$ is integrable by Cauchy–Schwarz and all its ordinary Fourier coefficients vanish. The primitive $K(s)=\int_0^s k(t)\,dt$ is absolutely continuous with $K(0)=K(1)=0$. Integration by parts shows that its nonconstant circle Fourier coefficients vanish. Subtract its mean and apply uniqueness in ordinary $L^2$; continuity gives $K$ constant everywhere.
- [An affine indefinite integral forces an almost everywhere constant integrand](../../../MeasureTheory/real-functions/absolutely-continuous-functions/ae-eq-of-integral-eq-affine.md): the constant primitive forces $k=0$ almost everywhere, applied to the real and imaginary parts. Hence $v=0$ in $L^2(W\,d\theta)$ and the closed image above is exactly the transform of $V_f$. At each $\theta$ the residual after subtracting $m(\theta)\widehat f$ is orthogonal to the sequence $(\widehat f(\theta+j))_j$, because $C-mW=0$, also when $W=0$. The bound on $|C|^2/W$ puts $m$ in the weighted space. Integration gives orthogonality to the whole closed image and subtracting the squared projection norm yields the stated error. In the example $C=1$ and $W=2$ throughout the unit interval.

## Sources

- C. de Boor, R. A. DeVore and A. Ron, "Approximation from shift-invariant subspaces of $L_2(\mathbb R^d)$", *Trans. Amer. Math. Soc.* 341 (1994), 787–806, doi:10.2307/2154583: in the authors’ version, Lemma 2.8 and Theorem 2.9, (2.10), (2.12), for the Fourier representation of the projection; (2.11) and the concluding identity in the proof of Theorem 2.20 for its squared error (not read; unverified). Here the spatial dimension is one and the angular frequency is $2πθ$.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1: the Fourier shift identity, Lemma 7.2, (7.5), printed p. 188, and Plancherel unitarity, Theorem 7.5, printed p. 190; here frequency is measured in cycles per unit.
