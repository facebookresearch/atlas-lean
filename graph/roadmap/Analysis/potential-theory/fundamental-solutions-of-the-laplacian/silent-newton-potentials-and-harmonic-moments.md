# When a compact source has zero exterior Newton potential

Let $R>0$, $B_R=\{x\in\mathbb R^3:|x|<R\}$, and let $f$ be a real smooth function with compact support in $B_R$. Use the sign convention $\Delta U=f$ and put

$$
 U(x)=-\frac1{4\pi}\int_{\mathbb R^3}\frac{f(y)}{|x-y|}\,dy.
$$

The following are equivalent:

1. $U(x)=0$ for all $|x|>R$.
2. $\int_{B_R} f(y)H(y)\,dy=0$ for every real harmonic polynomial $H$ in three variables, including the constant polynomial.
3. There exists $\phi\in C_c^\infty(B_R)$ such that $f=\Delta\phi$ on $\mathbb R^3$, with $\phi$ extended by zero.

In the third condition the compactly supported primitive is unique and is $U$ itself. Only harmonic polynomial moments are tested, not all polynomial moments.

## Depends on

- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): a polynomial is harmonic here when its Euclidean Laplacian is identically zero. Compact support in the open ball means the support stays a positive distance from its boundary.

## Proof depends on

- [Testing the free-space fundamental solution against a Laplacian](../green-s-identities-and-green-s-functions/fundamental-solution-tested-against-a-laplacian.md): write $\Phi(z)=-1/(4\pi|z|)$. The testing identity, with the two signs reversed from the linked convention, is $\int\Phi(z)\Delta h(z)\,dz=h(0)$ for a test function $h$. The kernel is locally integrable since its integral in absolute value near zero is proportional to $\int_0^1 r\,dr$. In $U(x)=\int\Phi(z)f(x-z)\,dz$ one may move every $x$ derivative onto $f$: on each compact set of $x$ all the translated supports lie in one bounded set of $z$, where $|\Phi|$ is integrable. Taking $h(z)=f(x-z)$ gives $\Delta U(x)=f(x)$. If $f=\Delta\phi$, the same identity with $h(z)=\phi(x-z)$ gives $U(x)=\phi(x)$, hence exterior vanishing and uniqueness. Conversely, if $U$ vanishes outside $\overline B_R$, integration by parts twice on any larger ball gives $\int fH=\int U\Delta H=0$ for every harmonic polynomial; all boundary terms vanish.
- [The function 1/|x| is harmonic on ℝ³ away from the origin](laplacian-inv-norm-eq-zero.md): assume now that all the harmonic moments vanish. Choose $0<\rho<R$ with $\operatorname{supp}f\subseteq\overline B_\rho$. For fixed $|x|>4\rho$, expand $|x-ty|^{-1}$ in powers of the real scalar $t$ at zero for $|y|\le\rho$. The binomial expansion of $|x|^{-1}(1-2t x\cdot y/|x|^2+t^2|y|^2/|x|^2)^{-1/2}$ converges absolutely and uniformly even on $|t|\le5/4$: the sum of the absolute bounds for the linear and quadratic terms is at most $5/8+25/256<1$. Grouping by powers of $t$ thus gives homogeneous polynomials $H_j(y)$ of degree $j$ and a uniformly convergent sum at $t=1$. They are harmonic: for $r>0$, $(r^{-1})^{\prime\prime}+2(r^{-1})^\prime/r=2/r^3-2/r^3=0$. Translation and scalar dilation show that for small real $t$ the kernel is harmonic in $y$ wherever $x-ty\ne0$ (at $t=0$ it is constant). Differentiate this identity $j$ times in $t$ at zero; all derivatives commute locally since the kernel is smooth there. This gives $\Delta H_j=0$ locally and hence as a polynomial identity. Termwise integration against $f$ now gives $U(x)=0$ for $|x|>4\rho$.
- [Harmonic functions with the same derivatives at a point of a connected open set coincide](../regularity-of-harmonic-functions/harmonic-functions-with-equal-derivatives-at-a-point-coincide.md): $U$ is harmonic on the connected open exterior $|x|>\rho$, because $\Delta U=f$. It and all its derivatives vanish at a point of the open region $|x|>4\rho$. Comparing with the zero harmonic function gives $U=0$ on the entire exterior $|x|>\rho$. Thus $U$ is smooth and supported in $\overline B_\rho\subset B_R$, so it supplies the compact primitive in condition 3.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=263), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2.1, (7.2.8), printed p. 253, for the three-dimensional free-space kernel with the sign convention of the Laplacian. Checking harmonicity of the radial kernel away from its pole is posed as an exercise in Exercise 7.2.1, printed p. 253. The harmonic-moment criterion, its compact-primitive equivalent, and the support conclusion are deductions here, not assertions of that formula or exercise.
