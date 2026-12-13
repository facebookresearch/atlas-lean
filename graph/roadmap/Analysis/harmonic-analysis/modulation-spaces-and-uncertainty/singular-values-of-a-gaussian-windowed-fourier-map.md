# Singular values of Fourier transformation through two Gaussian windows

Fix $a,b>0$. On complex $L^2(\mathbb R,dx)$, multiply the input by a Gaussian, take the unitary angular-frequency Fourier transform, and multiply the output by a second Gaussian:

$$
 (T_{a,b}f)(\xi)=\frac{e^{-a\xi^2/2}}{\sqrt{2\pi}}\int_{\mathbb R}e^{-i\xi x}e^{-bx^2/2}f(x)\,dx.
$$

Put $q=(\sqrt{1+ab}+\sqrt{ab})^{-1}$ and $\gamma=\sqrt{b^2+b/a}$. The operator is compact and its singular values in decreasing order, indexed from zero, are

$$
 s_n=q^{n+1/2},\qquad n=0,1,2,\ldots.
$$

Each is simple. A complete orthonormal family of right singular vectors is $e^{-\gamma x^2/2}p_n(x)$, where $p_n$ is the degree-$n$ orthonormal polynomial for $e^{-\gamma x^2}dx$ with positive leading coefficient. In particular $\|T_{a,b}\|=\sqrt q$, and a unit input attains this norm exactly when it is a scalar of modulus one times the normalized Gaussian of this width. For every integer $N\ge0$, the least operator-norm error among all bounded linear maps of rank at most $N$ is $q^{N+1/2}$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): both norms are for ordinary Lebesgue measure on the line. The Gaussian input factor is in $L^2$, so its product with every $L^2$ input is integrable.
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): we use the angular-frequency version of the unitary Fourier transform. Relative to the frequency convention with $e^{-2\pi i xw}$, the output variable is $\xi=2\pi w$ and the output is multiplied by $(2\pi)^{-1/2}$. This is an ordinary one-variable transform, not the short-time Fourier transform.
- [Singular value expansion of a compact operator](../../operator-theory/compact-and-fredholm/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md): the singular values are the positive square roots of the eigenvalues of $T^*T$, with multiplicity. We exhibit the full basis directly in the complex space.
- [Orthogonal polynomial for a weight](../../numerical-analysis/numerical-quadrature/orthogonal-polynomial-for-a-weight.md): here orthogonality is for a Gaussian weight on the whole real line. All moments exist, and the square of any nonzero real polynomial has strictly positive integral against that weight, so Gram–Schmidt gives the normalized $p_n$ uniquely.

## Proof depends on

- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): the displayed kernel has squared $L^2$ norm $(2\pi)^{-1}\int e^{-a\xi^2}d\xi\int e^{-bx^2}dx=1/(2\sqrt{ab})$. Hence $T=T_{a,b}$ is Hilbert–Schmidt and compact.
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md): in the Gram operator $T^*T$, integrating the two kernel factors in $\xi$ gives the real symmetric kernel $c\exp[-d(x^2+y^2)+e xy]$, with $c=(2\sqrt{\pi a})^{-1}$, $d=b/2+1/(4a)$ and $e=1/(2a)$. Indeed the Fourier integral of $e^{-a\xi^2}$ at angular frequency $x-y$ is $\sqrt{\pi/a}\exp[-(x-y)^2/(4a)]$ without a prefactor. Fubini applies first in matrix elements for bounded compactly supported inputs; the identity extends by density, as the resulting Gaussian kernel is square integrable ($2d>e$). Set $D=d+\gamma/2$ and $r=e/(2D)$. Then $\gamma^2=4d^2-e^2$, $d-e^2/(4D)=\gamma/2$, $r=q^2$, and $c\sqrt{\pi/D}=\sqrt r$. Acting on $y^j e^{-\gamma y^2/2}$ and completing the square gives $e^{-\gamma x^2/2}$ times $c\int(z+rx)^j e^{-Dz^2}\,dz$. This is a polynomial of degree $j$ in $x$ with leading coefficient $\sqrt r\,r^j$. Thus polynomials of degree at most $n$ times the Gaussian form invariant subspaces nested in $n$. Self-adjointness also preserves the orthogonal complement of each previous subspace. Their one-dimensional difference, spanned by $p_n(x)e^{-\gamma x^2/2}$, is therefore an eigenspace inside the degree-$n$ subspace, with eigenvalue $\sqrt r\,r^n$ by its leading coefficient. For $n=0$ take the previous subspace to be zero.
- [Approximate identities in L¹(ℝ)](../fourier-transform/approximate-identities/tendsto-e-lp-norm-convolution-rescale-su.md): to check that no singular modes were missed, let $v\in L^2$ be orthogonal to every polynomial times this Gaussian and put $h=v e^{-\gamma x^2/2}$. All moments of $h$ vanish. For every $s>0$, $|h|e^{s|x|}$ is integrable by Cauchy–Schwarz. Expanding $e^{-itx}$ in its power series under the integral with this bound (take $s>|t|$) gives $\int e^{-itx}h(x)\,dx=0$ for all real $t$. The convolution of $h$ with every mass-one centered Gaussian is zero: write the Gaussian by its absolutely integrable inverse Gaussian Fourier formula and use Fubini. The Gaussians of widths tending to zero are an approximate identity in $L^1$, so $h=0$ almost everywhere, hence $v=0$. This proves completeness. Taking positive square roots gives $s_n=q^{n+1/2}$, distinct since $0<q<1$. Expansion of any input in the resulting basis shows that only the first singular line attains the operator norm.
- [Eckart–Young theorem in operator norm](../../operator-theory/eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md): for the infinite-dimensional claim, project onto the first $N$ right singular vectors and then apply $T$. This has rank at most $N$. The squared norm of $T$ on the omitted coefficients is bounded by $s_N^2$ times their squared norm, with equality on the next singular vector. Conversely any map $S$ of rank at most $N$ kills some unit vector in the span of the first $N+1$ right singular vectors. On it $\|(T-S)v\|=\|Tv\|\ge s_N$, proving optimality even when the approximant is not diagonal in these modes.

## Related topics

- [Gaussian-window STFT of time-frequency shifted Gaussians](gaussian-stft-phase-space-localization.md): evaluates the STFT of a specified shifted Gaussian, rather than the singular spectrum of the ordinary Fourier transform with two windows.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=199), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, (7.3), printed p. 187, and Lemma 7.3, (7.8), printed pp. 188–189, for the Fourier convention and Gaussian transform; Theorem 6.7, printed p. 161, for compact-operator singular values. Density of orthogonal polynomials for exponentially decaying weights is posed as an exercise in Problem 10.5, printed p. 265; the Gaussian case is proved here. The Gaussian integral used in the normalization is posed as an exercise in Problem A.26, printed p. 327. Proving the compact norm identity (6.8), used here for the largest singular value, is posed as an exercise in Problem 6.6, printed p. 163. The geometric sequence, its window-dependent scale, and the resulting optimal rank errors are deductions here.
