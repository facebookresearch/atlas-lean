# Best finite-rank approximation of the opposite-face harmonic flux in a box

Let $D=(0,a)\times(0,b)$, $a,b,c>0$. On $D\times(0,c)$ solve $\Delta u=0$ with Dirichlet value $h$ at $z=c$ and zero on the other five faces. For finite double-sine polynomials $h$, take the **inward** derivative at the opposite face, $Th=\partial_z u|_{z=0}$. Identifying both faces with $D$, this map extends uniquely to a positive compact operator on $L^2(D)$. Put $k_{mn}=\pi\sqrt{m^2/a^2+n^2/b^2}$ for integers $m,n\ge1$. Its singular values are the numbers

$$
 s_{mn}=\frac{k_{mn}}{\sinh(c k_{mn})},
$$

ordered with multiplicity as $s_1\ge s_2\ge\cdots>0$. The least operator-norm error among all linear maps of rank at most $N$ bounded on $L^2(D)$ is $s_{N+1}$, achieved by keeping the $N$ lowest horizontal wavenumbers (ties may be split). Its logarithmic rate is

$$
 \log s_j=-2c\sqrt{\frac{\pi j}{ab}}+\tfrac12\log j+O(1)\qquad (j\to\infty).
$$

Thus small finite-rank errors coexist with an unbounded inverse on the range: transferring flux measurements back to top-face values amplifies a unit mode by $1/s_j$. No classical boundary trace at the top is asserted for arbitrary $L^2$ data.

## Depends on

- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): for finite sine sums both the top values and the increasing-$z$ derivative at the bottom are ordinary traces. The outward normal derivative at the bottom equals $-Th$.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/bounded-linear-operator.md): finite-rank error is measured as the supremum of the $L^2$ output error on the $L^2$ unit ball, not in the Hilbert–Schmidt norm.
- [Sine basis functions on $[0, 1]$](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md): the orthonormal modes on $D$ are $2(ab)^{-1/2}\sin(\pi mx/a)\sin(\pi ny/b)$, obtained by scaling the two interval bases.

## Proof depends on

- [The sine Hilbert basis consists of sine functions](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis-coe.md): the mode products are orthonormal by separate integration and complete by applying one-dimensional completeness successively to almost every slice and its Fourier coefficients. A horizontal mode of wavenumber $k$ has vertical solution $Z(z)=\sinh(kz)/\sinh(kc)$, since $Z^{\prime\prime}=k^2 Z$, $Z(0)=0$, $Z(c)=1$. Uniqueness for the finite-mode solution follows from the harmonic maximum principle applied to a zero-boundary difference. Hence its bottom derivative is $k/\sinh(kc)$. This positive quantity decreases strictly to zero: for $v>0$, $v\cosh v-\sinh v>0$ by differentiation from zero. Multiplying coefficients by these numbers therefore gives a bounded positive extension to $L^2$ and diagonal truncation converges in operator norm.
- [Finite-rank approximation of compact operators](exists-finite-rank-approx.md): here the best error is explicit. The first $N$ terms give residual norm $s_{N+1}$ by orthonormality. Any rank-at-most-$N$ competitor has a unit kernel vector in the span of the first $N+1$ modes, and on this span $T$ has norm from below at least $s_{N+1}$. To order the weights write $K_j$ for the $j$th smallest $k_{mn}$. Counting lattice points is equivalent to counting grid corners $(\pi m/a,\pi n/b)$ in a quarter disk of radius $K$. The rectangles of size $(\pi/a)\times(\pi/b)$ with these upper right corners cover the quarter disk of radius $K-\sqrt{(\pi/a)^2+(\pi/b)^2}$ up to its axes and lie in the quarter disk of radius $K$. Their areas give count $abK^2/(4\pi)+O(K+1)$, whence $K_j=2\sqrt{\pi j/(ab)}+O(1)$ also at repeated wavenumbers. Taking logs in $s_j=2K_j e^{-cK_j}/(1-e^{-2cK_j})$ proves the stated rate.
- [Weak maximum principle for subharmonic functions](../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-laplaci.md): for uniqueness the separated solutions are continuous up to the entire boundary, including the edges. The zero-boundary difference and its negative attain their maxima on the boundary. For complex data apply this to real and imaginary parts.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=247), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.6.2, (6.6.12)–(6.6.19), printed pp. 237–238. Ivrii separates the box problem with data on two opposite faces. Setting the bottom data to zero gives the displayed mode transfer. The compact extension, optimal rank error and ordered log-asymptotic are deductions.
