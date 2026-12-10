# Square-integrable kernels

A measurable kernel on a product of two σ-finite measure spaces need not have a value that is meaningful at any chosen point. Its square integral nevertheless controls an operator between the two complex $L^2$ spaces. The Hilbert–Schmidt norm recovers the kernel norm exactly, so the operator determines the kernel up to a product null set. For three σ-finite measure spaces, composition can be described directly on kernels: integrate the product of a row and a column over their common measure space. Neither continuity of the kernels nor a choice of coordinates in the $L^2$ spaces is needed.

- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): construction on classes, compactness, and the two operator norms.
- [Composition through the shared measure space](composition-through-the-shared-space.md): the product kernel, its norm estimate, and its action on an input function.

## The radial logarithmic kernel: a singular endpoint selects the modes

Let $\mu$ be the measure on $[0,1]$ given by $d\mu(t)=t\,dt$, and $H=L^2([0,1],\mu)$, a complex Hilbert space. For $f\in H$ and $s\in\,]0,1]$, put

$$
Tf(s)=\ln(s)\int_0^s f(t)\,d\mu(t)+\int_s^1\ln(t)\,f(t)\,d\mu(t).
$$

This is the operator of the real, symmetric, square-integrable kernel $k(s,t)=\ln(\max\{s,t\})$, so by the [square-integrable kernel theorem](operators-and-kernel-norms.md) $T$ is a continuous, self-adjoint, compact linear operator on $H$. For every $f\in H$, the function $Tf$ is continuous on $]0,1]$, satisfies $Tf(1)=0$ and extends continuously to $s=0$; if $Tf=\lambda f$ with $\lambda\neq0$, then $f$ is smooth. Zero is not an eigenvalue of $T$, and each eigenvalue has multiplicity one. There are a Hilbert basis $(e_n)_{n\in\mathbb N}$ of $H$ and pairwise distinct nonzero real numbers $(\lambda_n)_{n\in\mathbb N}$ with $Te_n=\lambda_ne_n$.

Source: Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique* (2018–19), E.31, p. 139](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=139), and its [solution, pp. 163–164](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=163), which shows the injectivity and the multiplicity one.

## Expansion

Derived here, not stated by the cited sources. The eigenvalues are $-1/k^2$ for the positive zeros $k$ of the Bessel function $J_0$, and zero is in the continuous spectrum.

On the unit disk, radial integration has weight $r\,dr$ (apart from the angular factor): this is $\mu$, with $r$ for the radius. Write $K(r,t)=\log(\max\{r,t\})$ for the kernel of $T$ with respect to that weight. For fixed $t$, the kernel is constant up to $r=t$, then follows $\log r$ up to its zero at the rim. It is unbounded only as $(r,t)\to(0,0)$, the corner of the product square where both radii tend to the disk centre. This is the radial operator, not the full two-dimensional disk Green kernel. Nevertheless, symmetry and integration on one triangle give

$$
\|K\|_2^2=2\int_0^1 r\log^2 r\int_0^r t\,dt\,dr=\frac1{32}.
$$

This is the squared Hilbert–Schmidt norm, not the squared operator norm. Compactness and self-adjointness alone do not say that zero is not an eigenvalue, or that every nonzero eigenvalue is simple.

Write $F(r)=\int_0^r t f(t)\,dt$. Integrating $\log(\max\{r,t\})=-\int_{\max\{r,t\}}^1 ds/s$ first in $t$ yields

$$
y(r)=(Tf)(r)=-\int_r^1 F(s)\,\frac{ds}{s},\qquad r y'(r)=F(r),\qquad y(1)=0.
$$

Indeed $\int_0^s t|f(t)|\,dt\le (s/\sqrt{2})\|f\|_{L^2((0,s),t\,dt)}$; thus the interchange is absolutely integrable even at $r=0$. This also gives a continuous representative with $y'(r)\to0$ at the centre. The boundary data are **zero flux at the centre and zero value at the rim**, not zero value at both ends. Using the same integral identity in the quadratic form gives

$$-\langle Tf,f\rangle=\int_0^1 |F(s)|^2\,\frac{ds}{s}.
$$

The bound above justifies this interchange too, with $|f|$ in place of $f$. Vanishing forces the continuous function $F$ to vanish, hence $rf(r)=F'(r)=0$ almost everywhere. Thus $T$ is injective and strictly negative in quadratic form, **not** bounded away from zero.

Which negative numbers actually occur? Set $\lambda=-1/k^2$ with $k>0$. An eigenfunction has a continuous representative $u$ and satisfies $(ru')'=-k^2ru$ on $(0,1]$, with $ru'(r)\to0$ and $u(1)=0$. Integrating from the centre twice gives $u=u(0)-k^2 L u$, where

$$
(Lv)(r)=\int_0^r\frac1s\int_0^s t v(t)\,dt\,ds.
$$

Now $L(r^{2m})=r^{2m+2}/(2m+2)^2$. After $m$ iterations the remainder is bounded uniformly by $\|u\|_\infty(k/2)^{2m}/(m!)^2$, so $u(r)=u(0)J_0(kr)$, with $J_0(z)=\sum_{m\ge0}(-z^2/4)^m/(m!)^2$. This is the order-zero [Bessel series](../../../special-functions/bessel-functions/bessel-j.md). The rim therefore requires $J_0(k)=0$. Conversely, at any positive zero the series gives a nonzero regular solution; its flux equation implies $(Tu)'=\lambda u'$, and both sides of $Tu=\lambda u$ vanish at the rim. This proves the eigenvalue equation, not just a necessary differential equation.

The nonzero spectrum is exactly $\{-1/k^2:k>0,\ J_0(k)=0\}$, with a one-dimensional eigenspace for each value. By the [compact self-adjoint range decomposition](../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md), these modes, normalised in $r\,dr$, form an orthonormal basis: the range is dense because $\ker T^*=0$. It is not all of $H$, since a compact surjection onto this infinite-dimensional space would give a compact identity by bounded inversion here. Consequently zero is in the continuous spectrum and there is no residual spectrum.
