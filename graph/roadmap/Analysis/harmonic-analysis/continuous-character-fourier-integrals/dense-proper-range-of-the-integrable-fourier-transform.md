# The Euclidean Fourier transform on $L^1$ has dense proper range

Let $n\ge1$ and use Lebesgue measure on $\mathbb R^n$. For $f\in L^1(\mathbb R^n;\mathbb C)$ set

$$\widehat f(p)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-ip\cdot x}f(x)\,dx.$$

By the Riemann–Lebesgue lemma on $\mathbb R^n$ (linked below), this is a bounded injective linear map into $C_0(\mathbb R^n;\mathbb C)$, the continuous functions vanishing at infinity with the supremum norm (written $C_\infty(\mathbb R^n)$ on the linked pages). Its range is dense but is not the whole space. Thus every such continuous function can be uniformly approximated by transforms of integrable functions, but not every one is itself such a transform.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the source consists of complex Lebesgue-integrable classes with the integral norm.
- [Fourier integral at an inverse continuous character](fourier-integral.md): use the inverse Euclidean character with angular frequency and the stated scalar normalization.
- [Riemann–Lebesgue lemma on $\mathbb R^n$](../../function-spaces/fourier-sobolev-spaces/riemann-lebesgue-on-euclidean-space.md): the same normalized transform is a bounded injective linear map from complex $L^1(\mathbb R^n)$ into the continuous functions vanishing at infinity; this page adds that its range is dense and proper.
- [The spaces $C_\infty^k(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/derivatives-vanishing-at-infinity.md): at order zero, the target space $C_0(\mathbb R^n;\mathbb C)$ with the supremum norm.

## Proof depends on

- [L¹ integral upper bound of a character Fourier value](norm-fourier-integral-le-integral-norm.md): the character has modulus one, so the sup norm of the transform is bounded by the integral norm times the normalization constant.
- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md): Schwartz functions transform to Schwartz functions. Approximation of integrable data by smooth compactly supported functions and the sup-norm estimate give continuity and decay for arbitrary integrable input.
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md): Schwartz inversion, with frequency rescaled for the chosen convention, puts all smooth compactly supported frequency profiles in the range.
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): adjoin the constants to the smooth compactly supported functions on the one-point compactification. Bumps separate points, including infinity. For a target vanishing there, subtract the approximant’s value at infinity to obtain approximants in $C_c^\infty$. Indeed, if a function that vanishes at infinity is within δ of a smooth compactly supported function plus a constant, the constant has modulus at most δ by evaluation at infinity. Subtracting it gives uniform error at most 2δ.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): pair a zero transform with Schwartz tests and use Fubini: $f$ pairs to zero with all Fourier transforms of Schwartz functions, hence with all smooth compactly supported tests.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): apply density in $L^1(|f|\,dx)$ to the conjugate phase of $f$ (real and imaginary parts separately). Vanishing of all test pairings then gives $\int|f|=0$. Density in ordinary $L^1$ also gives the smooth approximations used for decay.
- [Bounded inverse theorem](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-inverse-theorem.md): the target is Banach: it is the closed subspace of continuous functions on the one-point compactification that vanish at infinity. Since $L^1$ is Banach, surjectivity together with injectivity would force a bounded inverse. Take a nonzero smooth bump $\phi$ supported in $(0,1)^n$ and sum $e^{ikx_1}\phi(x-ke_1)$ for $1\le k\le m$. The supports are disjoint, so the input norm grows as $m\|\phi\|_1$. The transformed sum has uniformly bounded supremum: each term is bounded by $C(1+|p_1-k|)^{-2}$ by rapid decay of $\widehat\phi$, and the sum of these translates is bounded independently of $p_1$ and $m$. For $s=p_1$, each shell $j\le |s-k|<j+1$ contains at most two integer centers, so the bound is at most $2C\sum_{j\ge0}(1+j)^{-2}$. It cannot bound the input norms through an inverse as $m\to\infty$.

## Related topics

- [The Fourier coefficients of integrable circle functions form a proper subspace of $c_0$](../fourier-series/fourier-coefficients/riemann-lebesgue-lemma/proper-range-of-the-circle-fourier-coefficient-map-on-l1.md): the discrete frequency analogue for integrable functions on the circle.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=203), AMS Graduate Studies in Mathematics 157 (2014), §7.1, Lemma 7.7 and (7.13), p. 191, prove boundedness and injectivity into the space of continuous functions vanishing at infinity; the following paragraph explicitly states non-surjectivity. Schwartz inversion is Theorem 7.4, p. 189. Completeness of the target and uniform density of compactly supported smooth functions are posed as an exercise in Problem 7.5, p. 194. Density of the transform range is posed as an exercise in Problem 7.6(i), p. 194; the proof of non-surjectivity via the inverse is posed as an exercise in Problem 7.6(ii)–(iii), with the modulated-bump hint given for dimension one. The arguments above verify the exercise claims used here.
