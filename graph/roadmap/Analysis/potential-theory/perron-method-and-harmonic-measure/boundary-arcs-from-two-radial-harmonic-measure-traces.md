# Boundary arcs from two radial harmonic measure traces

Let $E$ be an unknown measurable subset of the unit circle. At two labeled angles $0$ and $\alpha$, observe the radial traces $u_E(r,0)$ and $u_E(r,\alpha)$, $0<r<1$, where $u_E(r,\phi)$ is the Poisson integral of the indicator $\mathbf 1_E$ over the unit circle at $re^{i\phi}$, against normalized arclength $d\ell=dt/(2\pi)$. The first ray fixes the angular origin, and the orientation and the second direction are known. Sets are identified up to arclength-null sets. These are readings of a single fixed set, not extrema over rearrangements or a distribution of readings over a circle.

If $\alpha/\pi$ is irrational, the two traces determine every measurable $E$. If $\alpha/\pi=p/q$ in lowest terms, $q\ge1$, let $R$ be rotation by $2\alpha$ and $S$ reflection in the real axis. Almost every orbit of the group they generate has $2q$ points, comprising the two rotation classes of $t$ and $St$. The only freedom is the following: on any measurable collection of orbits on which $E$ contains *all* of one rotation class and *none* of the other, interchange those two classes. Leave every other orbit unchanged. This gives precisely all measurable sets with the same full traces, up to null sets.

Suppose instead that $E$ is known to be a union of at most $m$ arcs, $m\ge1$. Merge touching arcs and ignore endpoint conventions; empty and full circles are allowed. There is uniqueness for **every** such set if and only if the angle ratio is irrational or $q>m$. In that case the two center jets through order $m$ (values and radial derivatives at zero) suffice, even against competing boundary densities $0\le g\le1$ not assumed binary. Order $m-1$ is insufficient, even at fixed nontrivial arclength. At $q\le m$ even the two entire traces need not distinguish two $q$-arc sets.

## Depends on

- [Poisson integral](../poisson-integral-formula-on-a-disc/poisson-integral.md): $u_E$ is the Poisson integral of $\mathbf 1_E$; changing $E$ on an arclength-null set does not change it.

## Proof depends on

- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md): write $f=\mathbf1_E$ and $c_k=\int f(t)e^{-ikt}d\ell(t)$. The Poisson kernel expansion, absolutely summable for fixed $r<1$, gives

$$u_f(r,\phi)=c_0+2\sum_{k\ge1}r^k\operatorname{Re}(e^{ik\phi}c_k).$$

This identity holds for every bounded real boundary density by termwise integration of the kernel; it does not assume pointwise convergence of the boundary Fourier series. Exact values on a radial interval determine the Taylor coefficients by analyticity. The common zeroth coefficient is the occupied fraction. At order $k\ge1$ the first ray gives $\operatorname{Re}c_k$ and the second gives $\cos(k\alpha)\operatorname{Re}c_k-\sin(k\alpha)\operatorname{Im}c_k$ (each multiplied by $2k!$ when expressed as a derivative). Whenever $\sin(k\alpha)\ne0$ these determine the whole complex coefficient. At irrational angle this holds for every $k$. The negative coefficients are complex conjugates; Fourier uniqueness for square-integrable functions now identifies the density almost everywhere.

**What the missing coefficients permit.** For one ray at $\phi$, its trace for a real difference $d$ vanishes exactly when $d(t)+d(2\phi-t)=0$ almost everywhere. In the angular coordinate centered at $\phi$, that sum is even. Its constant and cosine coefficients vanish exactly when all the radial Taylor coefficients vanish, and its sine coefficients are zero automatically. Fourier uniqueness gives the assertion in both directions. Hence two partners $f,g$ have difference $d=g-f$ odd under each of $S:t\mapsto-t$ and $S_\alpha:t\mapsto2\alpha-t$. In particular $d$ is invariant under their product $R=S_\alpha S$. Conversely $R$-invariance and oddness under $S$ imply oddness under $S_\alpha$ as well.

At a rational angle $R$ has exact order $q$ and $SRS=R^{-1}$. The two classes $\{R^j t:0\le j<q\}$ and $\{R^j St:0\le j<q\}$ coincide only on the finitely many reflection axes' boundary points. These exceptional points can be ignored. Because the group is finite, after discarding the group translates of the null exceptional sets for the functional identities, the identities hold at every point of every remaining orbit. There $d$ is a constant $c$ on one class and $-c$ on the other. A binary difference forces $c\in\{-1,0,1\}$. If $c$ is nonzero, on the class where $d=1$ the original must have been identically zero and on the class where $d=-1$ it must have been identically one. The alternative is exactly the stated interchange, while $c=0$ leaves that orbit unchanged. Conversely any measurable invariant union of such interchangeable orbits may be toggled: its difference is odd under both reflections. Measurability matters; the assertion does not prescribe arbitrary nonmeasurable choices of orbit representatives. In a uniqueness test for a particular set, there is genuine ambiguity exactly when the measurable union of its interchangeable orbits has positive arclength.

**Why the number of arcs changes the answer.** For irrational angle or $q>m$ none of the determinants $\sin(k\alpha)$ vanish for $1\le k\le m$. We therefore know $c_0,\ldots,c_m$. If $E$ is neither empty nor full, let $t_1,\ldots,t_{2l}$ be the distinct cyclic endpoints of its reduced arcs, $1\le l\le m$. There is a real trigonometric polynomial

$$T(t)=\pm\prod_{j=1}^{2l}\sin\big((t-t_j)/2\big)$$

strictly positive on the arc interiors and strictly negative in the complementary gaps. Indeed the sign changes at each simple endpoint; an even number of factors makes the product periodic and its exponential expansion has integer frequencies from $-l$ to $l$. Choose its global sign on one arc. For any $0\le g\le1$ with those same moments, $\int T(\mathbf1_E-g)d\ell=0$, whereas its integrand is nonnegative pointwise off the endpoints. Strict signs force $g=\mathbf1_E$ almost everywhere. This is a uniqueness certificate, not an assumption that the endpoints are already known to the observer. For explicit reconstruction one may test $1\le l\le m$ and solve the finite system for alternating, cyclically ordered endpoints $a_j,b_j$:

$$2\pi c_0=\sum_j(b_j-a_j),\qquad 2\pi i k c_k=\sum_j(e^{-ik a_j}-e^{-ik b_j}),\quad 1\le k\le m.$$

Use a lift of the circle with the arcs traversed from $a_j$ to $b_j$ and positive arc and gap lengths. Existence is guaranteed for promised data and uniqueness of the resulting set follows from the certificate. The constant sets follow directly from their mass. This argument uses the first $m$ complex moments only after resolving them from the two one-dimensional traces.

For $q\le m$ the two sets $\{t:\sin(qt)>0\}$ and $\{t:\sin(qt)<0\}$ are distinct unions of $q$ arcs. Reflection in either probing line changes the sign of $\sin(qt)$ because $q\alpha=p\pi$, so their difference has zero trace on both rays. This example includes $q=1$ (coincident or opposite probing directions).

Finally fix any occupied fraction $0<p_0<1$. Form $m$ equal arcs of length $2\pi p_0/m$, equally spaced at steps $2\pi/m$. The indicator is invariant under that rotation, hence $c_k=0$ for $1\le k<m$. Rotating the entire pattern by an angle not a multiple of $2\pi/m$ changes the set but preserves its mass and all those vanishing coefficients. For $m=1$ this just says the mass cannot locate a single arc. Thus no jets through order $m-1$ can yield uniform identification, even when full traces do identify the arcs and their arclength is prescribed.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4, (6.4.9)–(6.4.10), printed p. 227, and (6.4.12)–(6.4.14), printed pp. 228–229, for the disk harmonic expansion and Poisson formula. The two-ray inverse, measurable orbit ambiguities, arc threshold and finite jet count are deductions here.
