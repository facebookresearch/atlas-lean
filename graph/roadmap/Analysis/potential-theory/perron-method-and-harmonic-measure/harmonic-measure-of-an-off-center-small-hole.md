# Sharp Green-function bounds for the harmonic measure of an off-center circular hole

Fix $|a|<1$ in the complex plane and $0<\epsilon<1-|a|$. Remove the closed disk of radius $\epsilon$ about $a$ from the open unit disk to form $\Omega_\epsilon$. Write $H_\epsilon(z)$ for the harmonic measure of the inner circle at $z$: the harmonic function with boundary values one on the hole and zero on the unit circle. Put

$$
 G(z)=\log\left|\frac{1-\bar a z}{z-a}\right|,\qquad A=1-|a|^2,\qquad g_\pm=\log\frac{A\pm|a|\epsilon}{\epsilon}.
$$

The exact range bounds for the quotient throughout the open domain are

$$
 \inf_{z\in\Omega_\epsilon}\frac{H_\epsilon(z)}{G(z)}=\frac1{g_+},\qquad
 \sup_{z\in\Omega_\epsilon}\frac{H_\epsilon(z)}{G(z)}=\frac1{g_-}.
$$

In particular, for fixed $a$ and $\Lambda=\log(A/\epsilon)$, the first uniform relative error in approximating $H_\epsilon$ by $G/\Lambda$ satisfies

$$
 \lim_{\epsilon\downarrow0}\frac{\Lambda}{\epsilon}\sup_{z\in\Omega_\epsilon}
 \left|\frac{\Lambda H_\epsilon(z)}{G(z)}-1\right|=\frac{|a|}{1-|a|^2}.
$$

The bounds and the supremum include points arbitrarily close to either boundary. At $a=0$ the approximation is exact at every admissible radius.

## Depends on

- [Harmonic measure](is-harmonic-measure.md): the indicator of the inner circle is continuous on the two-component boundary. Thus its Dirichlet extension is the inner boundary mass for evaluation at each interior point.

## Proof depends on

- [Boundary values of the Perron envelope at barrier points](boundary-values-of-the-perron-envelope.md): every boundary point admits an exterior tangent closed disk meeting the closure of the domain only there: take a disk outside the unit circle for an outer point and a smaller disk inside the removed circle tangent at the specified inner point. If $c,r$ are its center and radius, $\log(r/|z-c|)$ is a continuous harmonic barrier, zero at tangency and strictly negative on the rest of the boundary. The Perron boundary theorem gives existence, continuity up to the boundary and uniqueness for the indicated data.
- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md): the logarithm of the distance to a fixed point is harmonic away from it (the radial Laplacian gives $-1/r^2+(1/r)(1/r)=0$). Thus $G$ is harmonic in $\Omega_\epsilon$: its denominator vanishes only in the removed disk, and for $a\ne0$ the numerator contributes a constant plus a log distance to $1/\bar a$, outside the unit disk. For $a=0$ its numerator is one. The identity $|1-\bar a z|^2-|z-a|^2=A(1-|z|^2)$ gives strict positivity inside and zero on the outer circle. On the inner circle $z=a+\epsilon e^{i\theta}$, $G=\log(|A-\bar a\epsilon e^{i\theta}|/\epsilon)$ has minimum $g_-$ and maximum $g_+$, attained there (constant if $a=0$). In particular $g_->0$ because $A>(1+|a|)\epsilon$.
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md): compare $G/g_+$ and $G/g_-$ with $H_\epsilon$. All three vanish on the outer circle; on the inner circle the first is at most one and the second at least one. The maximum principle on the two differences puts $H_\epsilon$ between them throughout. By approaching inner boundary points attaining $g_+$ and $g_-$, continuity gives the claimed infimum and supremum, not merely bounds. For the error set $\eta=|a|\epsilon/A$. Since $g_\pm=\Lambda+\log(1\pm\eta)$, the supremum is exactly the larger of $1-\Lambda/g_+$ and $\Lambda/g_--1$. For fixed nonzero $a$, multiplying either by $\Lambda/\epsilon$ gives limit $|a|/A$, since $\Lambda/g_\pm\to1$ and $\log(1\pm\eta)/\eta\to\pm1$. At $a=0$ the endpoints coincide and both errors vanish. No uniformity in a center moving toward the outer boundary is asserted.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=267), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2.5, Theorem 7.2.5(i), printed p. 257, for harmonic maximum and minimum comparison. Proving that the fundamental solution is harmonic away from its pole is posed as an exercise in Exercise 7.2.1, printed p. 253 (the planar logarithm is specified on p. 251). The disk comparison function, its sharp extremal ratios and the uniform relative-error limit are deductions here.
