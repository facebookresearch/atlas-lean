# Which pairs of radii determine a harmonic function on a disk?

Let $u$ be a real harmonic function on the open disk $|z|<R$ in the plane, and fix $0<\alpha\le\pi$. On each of the rays with arguments $0$ and $\alpha$, sample $u$ at any sequence of distinct positive radii tending to zero. The two sequences need not be the same. These data determine $u$ on the disk if and only if $\alpha/\pi$ is irrational.

More precisely, write the homogeneous term of degree $n\ge1$ in the Taylor expansion at the center as

$$
 r^n\big(a_n\cos(n\theta)+b_n\sin(n\theta)\big).
$$

Let $d_n,e_n$ be the coefficients of $r^n$ in the two radial Taylor series. The samples determine both series. In every degree $a_n=d_n$; if $\sin(n\alpha)\ne0$, then

$$
 b_n=\frac{e_n-d_n\cos(n\alpha)}{\sin(n\alpha)}.
$$

When $\alpha/\pi=p/q$ in lowest terms, the kernel consists exactly of the harmonic functions whose Taylor series at zero has zero constant term and contains only terms $b_{jq}r^{jq}\sin(jq\theta)$ for $j\ge1$. In particular $\operatorname{Im}(z^q)$ is a nonzero function invisible on both rays.

## Depends on

- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): harmonic means twice continuously differentiable with vanishing Laplacian in the open disk; no boundary trace at radius $R$ is required.

## Proof depends on

- [Harmonic functions are real-analytic](harmonic-functions-are-real-analytic.md): near zero write $u$ as its convergent Taylor series grouped in homogeneous polynomials $P_n$. Comparing degrees in $\Delta u=0$ gives $\Delta P_n=0$ (automatic for $n=0,1$). For $n\ge1$ write $P_n(r,\theta)=r^n H_n(\theta)$. The polar Laplacian gives $r^{n-2}(H_n^{\prime\prime}+n^2 H_n)=0$, hence $H_n=a_n\cos(n\theta)+b_n\sin(n\theta)$. The two radial restrictions are analytic near zero. If two such restrictions agree on their sample sequence, their difference cannot have a first nonzero Taylor coefficient: dividing by the corresponding power of $r$ would give a nonzero limit along zeros. This proves that each radial series is determined, including its constant term.
- [Harmonic functions with the same derivatives at a point of a connected open set coincide](harmonic-functions-with-equal-derivatives-at-a-point-coincide.md): evaluating $P_n$ in the two directions gives $d_n=a_n$ and $e_n=a_n\cos(n\alpha)+b_n\sin(n\alpha)$. For irrational $\alpha/\pi$ this gives both coefficients in every degree. Equality of all Taylor terms gives equality on the connected disk by the linked theorem. For rational $p/q$, the sine factor is zero exactly if $q$ divides $n$, giving the claimed necessary form of a zero-data germ. Conversely each allowed term vanishes on both rays. The radial restrictions then vanish near zero and on their entire ray segments: they are real-analytic on $(-R,R)$ in the signed radial coordinate, and the set where all derivatives vanish is closed by continuity and open by analyticity. Thus even samples outside the Taylor neighborhood vanish. The stated polynomial example has exactly one allowed term.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.6)–(6.4.10), printed p. 227, for the angular modes, radial Euler equation and regular disk expansion. The two-ray sampling criterion, coefficient recovery and exact nullspace are deductions here from those modes.
