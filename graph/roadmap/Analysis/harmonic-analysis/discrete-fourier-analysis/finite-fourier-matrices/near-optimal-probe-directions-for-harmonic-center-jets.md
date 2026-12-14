# Near-optimal probe directions for harmonic center jets

Choose $2\le k<n$ labeled rays from the center of the unit disk, at angles $\phi_j$ with weights $w_j>0$, $\sum_j w_j=1$. For a real harmonic function, the center Taylor coefficient of order $\ell$ on the ray at $\phi$ is $A_\ell\cos(\ell\phi)+B_\ell\sin(\ell\phi)$ for $\ell\ge1$; derivatives are divided by $\ell!$. At each order $1\le\ell<n$ take all $k$ readings, multiplying reading $j$ by $\sqrt{w_j}$. Measure conditioning by the least squared singular value over these orders, using the ordinary Euclidean norm on the two coefficients at each order. This criterion is invariant under reversing any probe direction and under common rotation. Put

$$z_j=e^{2i\phi_j},\qquad S_\ell=\sum_{j=1}^k w_j z_j^\ell,\qquad M=\max_{1\le\ell<n}|S_\ell|,\qquad b=\frac{n-k}{k(n-1)}.$$

The conditioning score is $(1-M)/2$, hence at most $(1-\sqrt b)/2$. The standard equality designs in this Fourier setting have equal weights and, up to rotation of the doubled angles, nodes $z_j$ indexed by a cyclic difference set in $\mathbb Z/n\mathbb Z$: each nonzero group element occurs equally often among ordered differences of distinct chosen sites.

There is an explicit rounding test even when the measured directions are not on a grid. Write $\varepsilon=M^2-b$, $\delta=\sqrt{n(n-1)\varepsilon}$, and set

$$ B=\frac{k}{n}\big(1+2\pi(n-1)\big),\qquad \delta_0=\min\left(1,\frac{n}{4k},\frac{n}{12k(n-1)},\frac{1}{2k^2(1+2B)}\right).$$

If $\delta<\delta_0$, rotate so that $z_1=1$ and round each $z_j$ to its nearest $n$th root of unity. The resulting sites are distinct and form an **exact** cyclic difference set. Each weight differs from $1/k$ by at most $\delta/n$, and each doubled-angle error in circle distance is at most $2\pi k\delta/n$. The angular error for a probe, modulo $\pi$, is half this. If there is no such difference set, every design has $M^2-b\ge\delta_0^2/[n(n-1)]$. The bound concerns excess above the Welch floor; that floor need not be the attained optimum for arbitrary $n,k$.

For $n=k+1$ the equality designs are exactly rotated grids with one site missing and equal weights. For every $k\ge2$, the exponent $1/2$ in the distance to these designs as a function of $\varepsilon$ cannot be increased when angles and weights are both allowed to vary. Distance here is the minimum over rotations and permutations of the maximum of the weight errors and shorter doubled-angle errors.

## Depends on

- [Entry formula of the normalized discrete Fourier matrix](dft-matrix-apply.md): write $\omega=e^{2\pi i/n}$. We use positive exponents for the sums on the $n$-grid, leaving off the unitary factor $1/\sqrt n$ and inserting $1/n$ in the inverse transform. This fixes the sign and normalization of the ordered-difference counts below.

## Proof depends on

- [Welch lower bound on mutual coherence](../../../../ComputerScience/machine-learning/transformers-and-language-models/mechanistic-interpretability/welch-lower-bound-on-mutual-coherence.md): apply the disk Poisson formula on any concentric disk of radius $0<R<1$, using the given harmonic function’s own values on that circle. For $r<R$ its angular expansion is a convergent power series in $r$, whose $r^\ell$ coefficient on ray $\phi$ is $A_\ell\cos(\ell\phi)+B_\ell\sin(\ell\phi)$. Thus each probe supplies one real reading at that order, the radial derivative divided by $\ell!$; row $j$ of the two-column observation matrix is $\sqrt{w_j}(\cos(\ell\phi_j),\sin(\ell\phi_j))$. Its $2\times2$ Gram matrix has diagonal entries $(1\pm\operatorname{Re} S_\ell)/2$ and off-diagonal entry $\operatorname{Im} S_\ell/2$. Its eigenvalues are $(1\pm|S_\ell|)/2$, which proves the score formula, including the rank-deficient case.

To apply the classical Welch bound, take the $n\times k$ matrix $V_{aj}=\sqrt{w_j} z_j^a$, $0\le a<n$. Its rows are unit vectors with pairwise inner-product magnitudes $|S_{|a-a'|}|$. Thus $M^2\ge b$. To quantify the defect rather than just recognize equality, use $\operatorname{tr}(V^*V)=n$ and the entries of $VV^*$ to obtain

$$D:=\|V^*V-(n/k)I\|_{HS}^2=n+2\sum_{\ell=1}^{n-1}(n-\ell)|S_\ell|^2-n^2/k\le\delta^2.$$

Indeed replacing all $|S_\ell|^2$ by $b$ gives zero on the right of the identity. In particular $n|w_j-1/k|\le\delta$ from a diagonal entry. Under the threshold hypothesis $w_j\ge1/(2k)$, and the off-diagonal entries give for $i\ne j$

$$ \left|\sum_{a=0}^{n-1}(\bar z_i z_j)^a\right|\le 2k\delta.$$

**Rounding and distinctness.** Take $i=1$. Multiplication by $1-\bar z_1 z_j$ shows $|1-(\bar z_1z_j)^n|\le4k\delta$. For a unit complex number, its angle distance from one is at most $\pi/2$ times the chord distance. Dividing the angle by $n$ gives a grid point $\omega^{a_j}$ within $\eta=2\pi k\delta/n$ of $z_j/z_1$ in angular distance. The threshold makes $\eta<\pi/n$, so nearest rounding is unique (and $a_1=0$). If two rounded sites coincided, their angular separation before rounding would be at most $2\eta$. Each of the first $n$ powers of their ratio would then have real part at least $1/2$, since $(n-1)2\eta<\pi/3$. Their geometric sum would have magnitude at least $n/2$, contradicting $2k\delta<n/2$. This also rules out repeated directions modulo $\pi$ below the threshold.

**An exact count from approximate moments.** Subtract the defect identity from its upper bound:

$$2\sum_{\ell=1}^{n-1}(n-\ell)(M^2-|S_\ell|^2)=\delta^2-D.$$

Every summand is nonnegative and $M^2-b=\varepsilon$, so $\big||S_\ell|^2-b\big|\le\delta^2$ at *each* nonzero order. Write $t_\ell=k^{-1}\sum_j\omega^{\ell a_j}$. Comparing first the weights and then the angles (chord distance is bounded by angle distance) gives $|t_\ell-\bar z_1^\ell S_\ell|\le k\delta/n+(n-1)\eta=B\delta$. Both magnitudes are at most one, hence $\big||t_\ell|^2-b\big|\le(1+2B)\delta$ since $\delta<1$.

Let $C_h$ count ordered pairs of rounded sites with difference $h$ modulo $n$, including the diagonal pairs at $h=0$. Its positive-sign Fourier transform is $k^2|t_\ell|^2$. If the nonzero-frequency squares were all $b$, inversion would give $C_h=k^2(1-b)/n=k(k-1)/(n-1)=:\lambda$ for $h\ne0$, since $t_0=1$ and the nonconstant characters sum to $-1$ at each nonzero $h$. The actual counts satisfy $|C_h-\lambda|\le k^2(1+2B)\delta<1/2$. Thus *all* nonzero counts are the same integer, and their sum $k(k-1)$ forces that integer to be $\lambda$. This proves both the rounding conclusion and the gap if no such set exists. In particular, at $\delta=0$ the original design already has the stated exact form. Conversely a difference set with equal weights has $C_0=k$ and $C_h=\lambda$ elsewhere; Fourier transformation gives $|t_\ell|^2=(k-\lambda)/k^2=b$ for $1\le\ell<n$. This is the usual harmonic-frame difference-set criterion; the small-defect rounding and gap use the additional estimates above.

**Sharpness with one missing site.** When $n=k+1$, removing one site from the full grid leaves exactly $n-2$ ordered pairs for every nonzero difference (of the original $n$ pairs exactly two involved the removed site). Start at this equality design and rotate to fix its first node at one. Use local angle coordinates for the remaining $k-1$ nodes and $k-1$ independent weights, fixing their sum. Positivity and distinctness are open conditions. The parameter space after this gauge fixing has real dimension $2k-2$. Consider the $n-1=k$ real smooth functions $|S_\ell|^2$ of these parameters. At equality $D=0$, and its differential is zero because it is a squared norm vanishing there. Differentiating the exact identity for $D$ gives a nontrivial linear relation among the $k$ differentials, with coefficients $n-\ell>0$. Their joint rank is at most $k-1$. Choose a nonzero tangent vector in their common kernel and move along it linearly in these coordinates. For small parameter $u$, every $|S_\ell|^2=b+O(u^2)$, so $0\le\varepsilon=O(u^2)$.

Yet the distance to any equality design is at least $c|u|$ for small $u$, for some $c>0$ depending on that fixed tangent vector and design. After the first node is fixed, permutations and choices of missing grid site give only finitely many exact labeled configurations. Locally the distance to the nearest such configuration in these coordinates is proportional to $|u|$. Allowing a free common rotation cannot defeat this estimate: if a rotated grid matches to angular error $e$, rotate its match for the first node to one, increasing all angular errors by at most $e$ while leaving the weights unchanged. The same argument includes optimal relabeling. This proves the lower distance bound modulo the full stated symmetries, so no uniform exponent greater than $1/2$ holds even at a fixed $k$. No sharpness of the numerical threshold $\delta_0$ is asserted.

## Related topics

- [Equiangular tight frames and Gerzon's upper bound](../../../../ComputerScience/machine-learning/transformers-and-language-models/mechanistic-interpretability/equiangular-tight-frames-and-gerzon-bound.md): gives the classical equiangular tight-frame setting and a dimension obstruction. The rounding obstruction above additionally uses the Fourier-row structure and integer differences.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4, (6.4.9)–(6.4.10), printed p. 227, and (6.4.12)–(6.4.14), printed pp. 228–229, for the angular expansion and disk Poisson formula. The weighted probe criterion, small-defect rounding threshold, nonexistence gap and one-hole stability exponent are deductions here.
