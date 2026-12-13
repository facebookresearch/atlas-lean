# Divided differences and sharp Hermite remainder bounds for a Cauchy transform

Let $\mu$ be a positive finite measure of mass $M>0$ supported on a real interval $[a,b]$, $a<b$, and set $F(z)=\int(t-z)^{-1}\,d\mu(t)$ for $z\notin[a,b]$. Take $m\ge1$ nodes $z_1,\dots,z_m$ outside that interval, allowing repetitions, and write $\omega_j(z)=\prod_{i=1}^j(z-z_i)$, with $\omega_0=1$. The unique polynomial $P$ of degree less than $m$ interpolating $F$ at these nodes in the Hermite sense is

$$
 P(z)=\sum_{j=1}^m\omega_{j-1}(z)\int\frac{d\mu(t)}{\omega_j(t)}.
$$

A node occurring $k$ times prescribes the value and the derivatives through order $k-1$. In particular the Newton coefficient for the first $j$ nodes (their confluent divided difference) is symmetric in those nodes. The quotient $(F-P)/\omega_m$ extends holomorphically across the nodes, with value everywhere off $[a,b]$ given by

$$
 H(z)=\int\frac{d\mu(t)}{(t-z)\omega_m(t)}.
$$

If all nodes are real and less than $a$, then for every real $x<a$, including the nodes themselves,

$$
 \frac{M}{(b-x)\omega_m(b)}\ \le\ H(x)\ \le\ \frac{M}{(a-x)\omega_m(a)}.
$$

The lower bound is attained exactly by $M\delta_b$ and the upper bound exactly by $M\delta_a$. Thus the bounds are sharp for fixed mass, support interval, evaluation point and node list, without presuming the sign of $\omega_m(x)$.

## Depends on

- [The divided difference is symmetric](dslope-comm.md): for two distinct nodes the divided difference is the difference quotient, and when they coincide it is the derivative. More generally the Newton coefficients multiply the successive products $1,\omega_1,\ldots,\omega_{m-1}$; repeated nodes encode derivative matching as above.

## Proof depends on

- [Joint continuity of the divided difference](continuous-on-uncurry-dslope.md): for the kernel $k_t(z)=1/(t-z)$ the elementary difference is $k_t(z)-k_t(w)=(z-w)k_t(z)k_t(w)$, as is seen by a common denominator. Its divided difference therefore extends through $z=w$ as $k_t(w)^2$, consistent with the holomorphic divided difference. For each $j$, subtract $\omega_j(z)/[(t-z)\omega_j(t)]$ from $\omega_{j-1}(z)/[(t-z)\omega_{j-1}(t)]$; the difference is $\omega_{j-1}(z)/\omega_j(t)$. Summing from $1$ to $m$ and integrating gives $F=P+\omega_m H$. This identity uses no division by differences *between* nodes.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): $|\omega_m(t)|$ has a positive minimum on the support interval. On any compact subset of its complement the denominators $t-z$ are uniformly bounded away from zero. Thus $H$ is holomorphic there: at any fixed $z_0$ outside the interval, expand $1/(t-z)$ in the powers of $(z-z_0)/(t-z_0)$ on the disk of half the distance to $[a,b]$. The integral norm bound times the uniform geometric-tail bound gives convergence of the integrated series. Consequently $F-P$ vanishes to at least the prescribed multiplicity at each node. Two candidate polynomials would differ by a polynomial of degree below $m$ divisible by the degree-$m$ product $\omega_m$, so they coincide. Applying the construction to each prefix gives the displayed coefficients, symmetric by the integral formula. Finally, when $x$ and every $z_i$ lie to the left of $a$, the positive denominator $(t-x)\prod_i(t-z_i)$ is strictly increasing for $a\le t\le b$. The minimum and maximum of its reciprocal give the bounds after integration. Its value lies strictly between the corresponding endpoint values at every interior point, and each extremum is reached at only one endpoint. Positivity and nonzero mass therefore force the asserted point mass in each equality case; substitution proves the converses.

## Related topics

- [Error of Hermite interpolation](../../../numerical-analysis/polynomial-and-spline-interpolation/hermite-interpolation-error.md): gives a mean-value remainder for real first-derivative data at distinct nodes; it does not identify the Cauchy-transform remainder measure or its extremizers.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.62) and Theorem 3.9, printed p. 112, for the Borel transform convention and its holomorphy off the measure support. The two-parameter resolvent identity is (2.84), §2.4, printed p. 85. The confluent Newton coefficients, exact multipoint error and its sharp one-sided endpoint bounds are deductions here, not statements of the cited formulas.
