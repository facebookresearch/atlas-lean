# Exact angular obstruction to two-ray harmonic recovery

Fix $R>0$ and $0 < \alpha\le\pi$. On the space of real harmonic functions on $|z| < R$, consider the sampling map

$$
u\longmapsto\bigl((u(r_k))_k,(u(s_ke^{i\alpha}))_k\bigr),
$$

where $(r_k)$ and $(s_k)$ are any two known sequences in $(0,R)$, each with distinct terms and tending to zero. The map is injective if and only if $\alpha/\pi$ is irrational. This is uniqueness from exact samples, not a stability estimate.

Let $d_n,e_n$ be the Taylor coefficients at zero of $t\mapsto u(t)$ and $t\mapsto u(te^{i\alpha})$, respectively. The samples determine $u(0)=d_0=e_0$. In the term $r^n(a_n\cos(n\theta)+b_n\sin(n\theta))$ of each positive degree $n$ in the expansion of $u(re^{i\theta})$, one has $a_n=d_n$ and, whenever $\sin(n\alpha)\ne0$,

$$
b_n=\frac{e_n-d_n\cos(n\alpha)}{\sin(n\alpha)}.
$$

If $\alpha/\pi=p/q$ for positive coprime integers $p,q$, the kernel consists exactly of the harmonic functions on the disk whose expansion has zero constant term and only terms of the form

$$
b_{jq}r^{jq}\sin(jq\theta),\qquad j\ge1.
$$

In particular, the kernel is independent of the two sequences and contains the nonzero function $z\mapsto\operatorname{Im}(z^q)$.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](real-analytic-function.md)

## Proof depends on

- [Sampled restrictions of a harmonic function to two radii](sampled-restrictions-of-a-harmonic-function-to-two-radii.md): at each positive degree the second coefficient is $e_n=d_n\cos(n\alpha)+b_n\sin(n\alpha)$. The expansion converges on the disk, so a series supported on the indicated sine modes vanishes along both rays.
- [Equality of unit-circle exponentials](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md): $\sin(n\alpha)=0$ exactly when $e^{in\alpha}=e^{-in\alpha}$, that is, when $n\alpha/\pi$ is an integer.
- [Harmonic functions with the same derivatives at a point of a connected open set coincide](harmonic-functions-with-equal-derivatives-at-a-point-coincide.md): for an irrational angle ratio, equality of the samples gives equal Taylor terms of every degree at the center.
- [Divisibility of a product through the gcd](../../../NumberTheory/primes-primality/divisibility-factorization/divisor-sets-gcds-and-least-common-multiples/int-dvd-mul-iff-div-gcd-dvd.md): since $\gcd(p,q)=1$, the condition $q\mid np$ is equivalent to $q\mid n$.
- [Harmonicity of the real and imaginary parts of a holomorphic function](../harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md): apply this to $z^q$ for the nonzero kernel example.

## Sources

The disk sampling criterion, recovery formula, and kernel are derived here.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.4.1, (6.4.6)–(6.4.10), printed p. 227 (not read; unverified): the angular modes $\cos(n\theta)$ and $\sin(n\theta)$ only.
- L. Flatto, D. J. Newman and H. S. Shapiro, *The level curves of harmonic functions*, Trans. Amer. Math. Soc. 123 (1966), 425–436, §III.1, pp. 425–426 (not read; unverified): for entire planar harmonic functions on two lines, uniqueness at irrational multiples of $\pi$ and nonzero examples at rational angles.
