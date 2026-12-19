# Critical point-interaction strengths determine a Robin interval problem

Fix a known finite interval $[a,b]$ and a known energy $E\in\mathbb R$. The unknown operator is $H=-d^2/dx^2+V$ on $L^2(a,b)$, with real continuous $V$ and finite real Robin coefficients

$$
 f'(a)=\alpha f(a),\qquad f'(b)=-\beta f(b).
$$

Assume $E$ is strictly below the lowest eigenvalue of $H$. At an interior point $x$, apply an attractive point interaction of strength $s\ge0$: subtract $s|f(x)|^2$ from the quadratic form of $H$. Let $s_*(x)$ be the strength at which the lowest eigenvalue reaches $E$. There is exactly one such strength. Below it the lowest eigenvalue is strictly above $E$; above it the lowest eigenvalue is strictly below $E$. At equality the eigenvalue is simple.

The exact range of reciprocal scans $g(x)=1/s_*(x)$ is **all restrictions to $(a,b)$ of strictly positive real $C^2[a,b]$ functions**, with no additional endpoint compatibility conditions. Given $g$, including its unique extension and one-sided endpoint derivatives, the recovered coefficients are

$$
 V(x)=E+\frac{2g(x)g''(x)-g'(x)^2+1}{4g(x)^2},\qquad
 \alpha=\frac{g'(a)+1}{2g(a)},\qquad \beta=\frac{1-g'(b)}{2g(b)}.
$$

The scan also determines the entire integral kernel of $(H-E)^{-1}$ with respect to ordinary Lebesgue measure:

$$
 G_E(y,z)=\sqrt{g(y)g(z)}\exp\!\left(-\frac12\left|\int_y^z\frac{dt}{g(t)}\right|\right).
$$

In particular the two endpoint coefficients are labeled by their positions, not just determined as an unordered pair.

## Depends on

- [Left branch of the Green kernel](kernel-of-le.md): for real endpoint solutions $u,w$ of $f^{\prime\prime}=(V-E)f$, normalize $u(a)=w(b)=1$, $u^\prime(a)=\alpha$, $w^\prime(b)=-\beta$. Let $W=u^\prime w-u w^\prime$, constant by the ODE. The left branch of the Green kernel is $G_E(y,z)=u(y)w(z)/W$ for $y\le z$, and symmetry gives the other branch. The normalization is for $-d^2/dx^2$; the derivative jump, right minus left, is $-1$. Below we verify positivity and the evaluation property away from the endpoints.

## Proof depends on

- [Weak lower semicontinuity of norm lower semicontinuous convex functions](../../../hilbert-spaces/weak-lower-semicontinuity-and-minimization/weak-lower-semicontinuity-of-convex-functions.md): write $q_E(f)=\int_a^b (|f'|^2+(V-E)|f|^2)+\alpha|f(a)|^2+\beta|f(b)|^2$ on $H^1(a,b)$, using absolutely continuous representatives. The perturbed lowest level minus $E$ is the minimum of $q_E(f)-s|f(x)|^2$ at $\|f\|_2=1$. To justify the minimum even for negative Robin coefficients, put $\ell=b-a$. Integrating the inequality $|f(t)|^2\le |f(y)|^2+2\int_a^b|f f'|$ over $y$ and dividing by $\ell$ bounds each point value squared by $\|f\|_2^2/\ell+2\|f\|_2\|f'\|_2$. Completing the square shows that the form is bounded below and any normalized minimizing sequence is bounded in $H^1$. Such a sequence has a weakly convergent subsequence and a further uniformly convergent subsequence: the pointwise bound is uniform and $|f(t)-f(y)|\le\|f'\|_2\sqrt{|t-y|}$ gives equicontinuity. The limits agree in $L^2$. All terms except the squared derivative norm converge, and that norm is weakly lower semicontinuous. The minimum is attained. Variation against arbitrary $H^1$ tests gives the differential equation off $x$, the two Robin conditions and $f'(x+)-f'(x-)=-s f(x)$ by integration by parts. Conversely every eigenfunction satisfies the corresponding form identity. At $s=0$ the assumed gap gives $q_E(f)\ge c\|f\|_2^2$ with $c>0$.
- [Diagonal value of a two-solution Green kernel](kernel-self.md): neither endpoint solution vanishes on $[a,b]$. If $u$ had a zero to the right of $a$, truncating it to zero there and beyond would give a nonzero $H^1$ function with $q_E=0$: integration by parts on the retained interval cancels the Robin term and the other boundary value is zero. This contradicts the gap. The reversed argument applies to $w$. Their normalizations give $u,w>0$. On the full interval integration by parts gives $q_E(u)=u(b)(u'(b)+\beta u(b))=u(b)W>0$. Thus $G_E(x,x)=u(x)w(x)/W$ is strictly positive and $C^2$ all the way to both endpoints.
- [Derivative jump of the Green kernel at the diagonal](deriv-within-kernel-jump.md): for interior $x$, let $G_x(y)=G_E(y,x)$ and polarize $q_E$ with the first entry conjugate-linear. The two branches of $G_x$ solve the homogeneous equation, satisfy the appropriate Robin conditions, agree at $x$, and have derivative jump $-W/W=-1$. Integration by parts on the two subintervals gives $q_E(G_x,f)=f(x)$ for every $f\in H^1$. In particular $q_E(G_x)=G_x(x)$. The Cauchy–Schwarz inequality in this positive form is sharp here: $|f(x)|^2\le G_x(x)q_E(f)$, with equality exactly for scalar multiples of $G_x$. If $s<1/G_x(x)$ the perturbed form is bounded below by $(1-sG_x(x))c\|f\|_2^2$; if $s=1/G_x(x)$ its nullspace is exactly $\mathbb C G_x$. For $s>1/G_x(x)$, testing with $G_x$ gives a negative value. This proves the strict crossing and identifies the measured reciprocal with the unperturbed diagonal.
- [Right branch of the Green kernel](kernel-of-lt.md): the two endpoint factors can now be separated using their Wronskian. From $g=uw/W$ one has $g'/g=u'/u+w'/w$ and $1/g=u'/u-w'/w$. Their half-sum and half-difference give the two logarithmic derivatives $(g'+1)/(2g)$ and $(g'-1)/(2g)$. Evaluating them at their respective endpoints recovers $\alpha,\beta$. Differentiating the first and adding its square gives $u''/u=V-E$ and the displayed recovery formula. Integrating the logarithmic derivatives gives $u,w$ proportional respectively to $\sqrt{g}\,e^{F}$ and $\sqrt{g}\,e^{-F}$, with $F(x)=\tfrac12\int_a^x dt/g(t)$. The product of their proportionality constants is $W$, by the diagonal identity. Thus for $y\le z$ the left and right solutions yield the stated exponential with exponent $F(y)-F(z)$; symmetry handles $z\le y$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): conversely start with an arbitrary strictly positive $g\in C^2[a,b]$ and define $V,\alpha,\beta$ by the displayed formulas. Set $u=\sqrt g\,e^F$, $w=\sqrt g\,e^{-F}$. Their logarithmic derivatives are exactly those above, so direct differentiation gives $u''=(V-E)u$ and $w''=(V-E)w$; they satisfy their respective boundary conditions, are positive and have $u'w-uw'=1$. It remains to prove that $E$ is strictly below the unperturbed bottom, not merely outside the spectrum. Writing $f=u h$ in the form and integrating the derivative of $u u'|h|^2$ gives the ground-state identity

$$
 q_E(f)=\int_a^b u^2 |h'|^2\,dt+\frac{|f(b)|^2}{g(b)}.
$$

Indeed the left endpoint contribution vanishes, while $u'(b)/u(b)+\beta=1/g(b)$. Both terms are nonnegative and together bound $\|f\|_2^2$ from below up to a positive constant: $|h(t)|\le |h(b)|+\sqrt\ell\|h'\|_2$ by Cauchy–Schwarz, and $u$ has a positive minimum and finite maximum on the interval. This proves the strict gap. With these endpoint solutions and unit Wronskian, the evaluation and crossing argument gives $s_*(x)=1/g(x)$ at every interior $x$. Rescaling the endpoint solutions does not change their kernel. Thus every claimed scan actually occurs, and the reconstruction proves uniqueness.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.2, Lemma 9.7, (9.27)–(9.28), printed pp. 224–225, for the resolvent kernel constructed from the left and right endpoint solutions. The critical-strength characterization, its exact range, the Robin recovery and full-kernel formula, and the positive-form converse are deductions here.
