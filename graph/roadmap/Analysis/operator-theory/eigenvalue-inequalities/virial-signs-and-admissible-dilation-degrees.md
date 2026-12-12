# Eigenvalue signs and possible scaling degrees of relatively bounded potentials

On $L^2(\mathbb R^n)$, $n\ge1$, put $H_0=-\Delta$ with domain $H^2(\mathbb R^n)$ and $(U_s v)(x)=e^{-ns/2}v(e^{-s}x)$. Let $V$ be symmetric on $D(H_0)$ and suppose $\|Vv\|\le c\|H_0v\|+d\|v\|$ there for finite $c,d\ge0$. Assume $U_{-s}VU_s=e^{-\alpha s}V$ on this domain for all $s\in\mathbb R$, with real $\alpha\ne0$. For $H=H_0+V$ on $D(H_0)$, a normalized eigenvector $H\psi=E\psi$ satisfies

$$
2T+\alpha W=0,\qquad E=(1-2/\alpha)T,\qquad T=\langle\psi,H_0\psi\rangle>0,\quad W=\langle\psi,V\psi\rangle.
$$

Thus every eigenvalue is negative when $0<\alpha<2$, and only zero can be an eigenvalue when $\alpha=2$. When $\alpha<0$ or $\alpha>2$ the hypotheses actually force $V=0$ on $D(H_0)$, so there are no eigenvalues in those cases. These are restrictions on possible eigenvalues, not assertions that any exist.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the sum is taken on the free domain; symmetry lets the sum be moved between the two arguments of the inner product there.
- [Strongly Continuous Unitary Representation](../../not-yet-classified/covariant-representation/strongly-continuous-unitary-representati.md): $U_s$ denotes normalized spatial dilation, with $U_s^*=U_{-s}$; only its finite actions on the eigenvector will be used.

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): complex $L^2$ inputs admit smooth compactly supported approximants by treating real and imaginary parts separately. After the direct unitarity check, the approximation argument below therefore applies.
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): the change of variable $x=e^s y$ gives unitarity. For smooth compactly supported functions, dominated convergence gives $U_s v\to v$ at $s=0$. By density and the common norm one bound this holds on $L^2$. Applying the same change of variables to the defining weak derivative identities gives $\partial_j U_s v=e^{-s}U_s\partial_jv$ and likewise a factor $e^{-2s}$ for second derivatives. Thus $U_s$ preserves the free domain in both directions and $U_{-s}H_0U_s=e^{-2s}H_0$ there.
- [Fourier realization of the negative Laplacian](../integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): the kinetic expectation is $\int |\xi|^2|\widehat\psi(\xi)|^2\,d\xi$, strictly positive since the only zero of its weight is a null set. Now $E$ is real by symmetry, so $\langle\psi,(U_s H-HU_s)\psi\rangle=0$. Put $H(s)=U_{-s}HU_s$. For $s\ne0$ the last identity reads $\langle U_{-s}\psi,(H-H(s))\psi/s\rangle=0$. The first argument tends in norm to $\psi$, and the second tends to $(2H_0+\alpha V)\psi$ by the two explicit scalar scaling laws. No derivative of $U_s\psi$ is taken. Since $E=T+W$, this proves the balance and sign statements.
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md): apply the relative norm estimate to $U_s v$ and use norm preservation. It yields $\|Vv\|\le c e^{(\alpha-2)s}\|H_0v\|+d e^{\alpha s}\|v\|$ for each $v\in D(H_0)$. For $\alpha>2$ let $s\to-\infty$; for $\alpha<0$ let $s\to+\infty$. Both terms vanish, so $Hv=H_0v$. A free eigenvector would have Fourier transform supported on a single level set of $|\xi|^2$, of Lebesgue measure zero, which contradicts normalization.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=273), AMS Graduate Studies in Mathematics 157 (2014), §10.2. The general homogeneous-degree virial identity is posed as an exercise in Problem 10.1, printed p. 261, extending Theorem 10.4, (10.8)–(10.13), p. 259. The exclusion of nonzero relatively bounded potentials outside the degree range is a deduction by scaling the norm estimate; it is not a bound-state existence statement from Corollary 10.5.
