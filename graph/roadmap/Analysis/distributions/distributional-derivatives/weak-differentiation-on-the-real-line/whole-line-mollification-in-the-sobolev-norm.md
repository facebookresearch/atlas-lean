# Whole-line mollification in the Sobolev norm

Hunter and Nachtergaele state the following approximation theorem in *Applied Analysis*, §10.4, Theorem 10.19, p. 263 (not read; unverified).

Let $k$ be a nonnegative integer and $u\in H^k(\mathbb R;\mathbb C)$: $u$ and its weak derivatives $D^j u$ through order $k$ are square-integrable, with $D^0u=u$. Choose a smooth nonnegative kernel $\rho$ of integral one with support $[-1,1]$. For $\varepsilon>0$ set $\rho_\varepsilon(t)=\varepsilon^{-1}\rho(t/\varepsilon)$ and form the convolution

$$
u_\varepsilon(x)=\int_{\mathbb R}\rho_\varepsilon(x-y)u(y)\,dy.
$$

The function $u_\varepsilon$ is smooth. For every $0\le j\le k$, its classical derivative of order $j$ satisfies

$$
u_\varepsilon^{(j)}(x)=(\rho_\varepsilon*D^j u)(x)\quad(x\in\mathbb R),
\qquad
\lim_{\varepsilon\downarrow 0}\|u_\varepsilon^{(j)}-D^j u\|_{L^2(\mathbb R)}=0.
$$

There also exist smooth, compactly supported functions $h_n$ on $\mathbb R$ with $\|h_n^{(j)}-D^j u\|_{L^2(\mathbb R)}\to0$ for every $0\le j\le k$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): applied to real and imaginary parts for complex functions.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): take $n=1$ and $p=2$, componentwise for complex functions.
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): applied to real and imaginary parts for complex tests.
- [Mixed partial derivative](../../../function-spaces/sobolev-embedding-theorem/mixed-deriv.md): in one dimension the multi-index $(j)$ gives the $j$th derivative, componentwise for complex functions.
- [Mollifier Rescaled](../../../function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [Mollification](../../../function-spaces/sobolev-spaces-and-variational-foundations/mollification.md): use the real-valued kernel on the real and imaginary parts of the input.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [A bounded bilinear pairing preserves the Hölder exponents](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-pairings-of-lp-functions/a-bounded-bilinear-pairing-preserves-the-h-lder.md), for local integrability on bounded intervals
- [Differentiating the right factor of a convolution](../../../calculus-in-normed-spaces/smooth-maps/differentiation-of-convolutions/differentiating-the-right-factor-of-a-convolutio.md), with the smooth kernel as right factor
- [Affine precomposition of a test function](../../test-function-pullbacks/affine-precomp.md)
- [Young's inequality for the convolution of an integrable and a square-integrable function on the real line](../../../harmonic-analysis/fourier-transform/convolution-operators-with-integrable-kernels/young-s-inequality-for-l1-and-l2-convolution.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md), with the complex plane as a real normed space
- [Invariance of the Bochner integral under $x \mapsto g - x$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../test-function-partition-of-unity.md), for existence of a cutoff equal to one on the unit interval
- [Multi-index Leibniz rule for a smooth compactly supported factor](../higher-order-sobolev-differentiation/multi-index-leibniz-rule-for-a-smooth-compactly-supported-factor.md), in dimension one on each real component for positive orders
- [Iterated derivatives under scalar dilation](iterated-derivatives-under-scalar-dilation.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the squared error of the undifferentiated cutoff term

## Expansion

- Establish $\|\rho_\varepsilon*f-f\|_{L^2(\mathbb R)}\to0$ as $\varepsilon\downarrow0$ for every $f\in L^2(\mathbb R;\mathbb C)$ with the kernel above.
- For a real $\chi\in C_c^\infty(\mathbb R)$ equal to one on $[-1,1]$, $v_R(x)=\chi(x/R)u(x)$ belongs to $H^k$ for $R>0$ and $\|D^jv_R-D^ju\|_{L^2(\mathbb R)}\to0$ as $R\to\infty$ for each $0\le j\le k$.
- Mollification commutes with weak derivatives, with the support bound.

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, ch. 10, §10.4, (10.27)–(10.28), p. 260, Theorem 10.16, p. 261, Definition 10.17 and the following paragraph, p. 262, and Theorem 10.19 and its proof, p. 263 (not read; unverified).

## Related topics

- [Local smooth approximation of Sobolev functions by mollification](../../../function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md)
- [Meyers–Serrin theorem (H = W)](../../../function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md)
