# Spectral laws from resolvent phase on an exterior ray

Let $a\in\mathbb R$ be known and $\mu$ a probability measure with compact support contained in $(a,\infty)$. Its scalar resolvent is $m(z)=\int (E-z)^{-1}\,d\mu(E)$. At each positive frequency $y$ observe only $\theta(y)=\arg m(a+iy)$, with its actual first-quadrant value, not its modulus or either component. The phase on that single exterior ray determines the entire law. The normalization to unit mass matters: multiplication of a positive measure by a positive constant preserves every phase.

For any reference $c>0$, the values on the real axis to the left of the observation line are

$$ m(a-x)=\frac{1}{x+c}\exp\!\left(\frac{2}{\pi}\int_0^\infty\frac{y[\theta(y)-\arctan(y/c)]}{x^2+y^2}\,dy\right),\qquad x>0.$$

These values give the exact range test below. The exterior hypothesis cannot in general be dropped. If the measure is known to have at most $n\ge1$ atoms, then **any $2n-1$ distinct positive frequencies suffice**; for every preassigned list of at most $2n-2$ frequencies there are distinct probabilities with exactly $n$ atoms strictly above $a$ giving all the same phases on that list.

## Depends on

- [Scalar spectral measure of a vector](../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): a compact scalar spectral law in a unit vector is a positive probability on real energies. Resolvent measurements probe this law, not unseen eigenvalues or their multiplicities. Conversely any compact probability here is a spectral law by taking multiplication by energy on $L^2(\mu)$ in the constant unit vector. With $s=E-a$ and shifted law $\nu$, put $F(w)=\int(s+w)^{-1}\,d\nu(s)$. Then $F(x)=m(a-x)$ and $F(iy)=\overline{m(a+iy)}$. Both real and imaginary parts of the measured $m(a+iy)$ are strictly positive.

## Proof depends on

- [Hausdorff positivity criterion](../integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md): first derive the real-axis formula without assuming a modulus normalization at a finite frequency. On the closed right half-plane $F$ has strictly positive real part, since $s$ is bounded below by a positive number. Define $L(w)=\log(w+c)+\log F(w)$ with each logarithm real on the positive real axis. These logarithms are holomorphic on a neighborhood of the closed half-plane (one can extend a little to the left). Uniformly on large right semicircles $F(w)=1/w+O(|w|^{-2})$ by compact support and mass one. Thus $L(w)=O(|w|^{-1})$: the logarithm of $(w+c)F(w)$ near one is the same branch by agreement on the positive real axis. On the upper imaginary axis $\operatorname{Im}L(iy)=\arctan(y/c)-\theta(y)$, and $L(-iy)=\overline{L(iy)}$.

Apply the Cauchy formula on a right semicircle enclosing $x>0$, and separately integrate against the kernel with pole $-x$ outside it. The semicircular contributions tend to zero by the decay. Orienting the straight edge downwards gives

$$L(x)=\frac1{2\pi}\int_{-\infty}^{\infty}\frac{L(iy)}{x-iy}\,dy,\qquad 0=\int_{-\infty}^{\infty}\frac{L(iy)}{x+iy}\,dy.$$

Subtract the second kernel in the first integral. The difference is $2iy/(x^2+y^2)$; symmetry cancels the contribution of the real part of $L(iy)$ and doubles that of its imaginary part. Exponentiating gives the formula. The integral converges absolutely: the imaginary part is $O(1/y)$ at infinity and is bounded near zero. As a contrast, put equal masses at $a-d$ and $a+d$ with any $d>0$. Then $m(a+iy)=iy/(d^2+y^2)$ has phase $\pi/2$ at every frequency independently of $d$, so an interior line need not even reveal the width.

**Range of the full ray.** Fix one $c>0$. Require the proposed phase to be continuous with values strictly between zero and $\pi/2$, and $\theta(y)-\arctan(y/c)=O(1/y)$ at infinity. Use the displayed integral to define $F(x)$ for $x>0$. Expand at $x=1$ to get $M_0=1$ and

$$M_j=\frac{(-1)^{j-1}}{(j-1)!}F^{(j-1)}(1),\qquad j\ge1.$$

Require these derivatives to exist. For a realization they are the moments of $v=(1+s)^{-1}$: differentiation of the Stieltjes kernel gives $M_j=\int(1+s)^{-j}d\nu(s)$. Test $\sum_{l=0}^k(-1)^l\binom{k}{l}M_{j+l}\ge0$ for every $j,k\ge0$. Hausdorff positivity gives a probability on $[0,1]$, unique because polynomials are uniformly dense in continuous functions. Require its support to be contained in a compact subinterval of $(0,1)$; exclusion only of endpoint atoms would not guarantee compact support strictly above $a$ after inversion. Send $v$ back to $E=a+1/v-1$, and check that this candidate's phases agree with the proposed ones everywhere. These tests are necessary by the integral identity, and sufficient by the final comparison. They also prove uniqueness, since the candidate was constructed using only the phases. Alternatively once $F$ is known its analytic continuation gives the Borel transform and the law by Stieltjes inversion.

**Finite atomic data.** Number the distinct shifted sites $0<s_1<\cdots<s_l$ with masses $w_j>0$ summing to one. Define the real polynomials

$$Q(z)=\prod_{j=1}^l(s_j-z),\qquad N(z)=\sum_{j=1}^l w_j\prod_{k\ne j}(s_k-z),\qquad C(z)=N(z)Q(-z).$$

At $iy$, $C(iy)=|Q(iy)|^2 m(a+iy)$, so its phase is exactly the observation. The polynomial $C$ has degree $2l-1$ and fixed leading coefficient $(-1)^{l-1}$. Its negative roots are the $-s_j$ and its positive roots are simple and strictly interlace the $s_j$, one in each gap. In fact $N/Q$ is strictly increasing between adjacent poles (its derivative is the sum of the $w_j/(s_j-z)^2$ for real $z$ off the poles), with opposite infinite limits in each open gap. This accounts for all $l-1$ zeros of $N$, including the empty list for $l=1$.

Conversely those root and leading-coefficient conditions on $C$ give exactly such an atomic probability. Take $Q$ from its negative roots, put $N=C/Q(-z)$, and use $w_j=N(s_j)/\prod_{k\ne j}(s_k-s_j)$. The interlacing gives the same sign $(-1)^{j-1}$ for numerator and denominator, so all residues in the convention $w_j/(s_j-z)$ are positive. Their sum is one by the leading term of $N/Q$ at infinity. This also recovers the unique law represented by a given $C$.

Consider two candidates of sizes $l,l'\le n$ with phase polynomials $C_1,C_2$. At every frequency of agreement, $C_1(iy)\overline{C_2(iy)}$ is positive real. The real odd polynomial $C_1(z)C_2(-z)-C_1(-z)C_2(z)$ therefore vanishes at both $\pm iy$ and at zero. Its degree is at most $4n-3$, since the top possible degree $4n-2$ is even. With $2n-1$ distinct positive frequencies there are at least $4n-1$ distinct roots. Hence the polynomial is identically zero. On the whole positive imaginary ray the quotient $C_1(iy)/C_2(iy)$ is consequently real and never zero or infinite, and is positive by continuity from one measured point. The phases agree everywhere, so the full-ray result proves equality. A finite reconstruction can try each $1\le l\le n$: solve the real linear constraints $\operatorname{Im}(e^{-i\theta_j}C(iy_j))=0$ on the coefficients with their prescribed leading coefficient, retaining only the prescribed root patterns and $\operatorname{Re}(e^{-i\theta_j}C(iy_j))>0$. The preceding correspondence gives exactly the compatible atomic laws.

**Why every shorter fixed list fails.** Start with any $n$ distinct positive shifted sites and strictly positive masses. The corresponding $C$ has only simple real roots, separated from zero and obeying strict interlacing after reflection of its negative roots. At $m\le2n-2$ specified frequencies take its measured angles $\theta_j$. There is a nonzero real polynomial $H$ of degree at most $2n-2$ satisfying $\operatorname{Im}(e^{-i\theta_j}H(iy_j))=0$ for all $j$: these are at most $m$ real homogeneous linear constraints on $2n-1$ coefficients. For sufficiently small nonzero real $\epsilon$, $C+\epsilon H$ retains its leading coefficient, its real roots and their strict inequalities. To see the latter, choose disjoint small sign-changing brackets around all simple roots narrow enough to preserve the ordering even after reflecting the negative brackets. Small perturbations preserve the endpoint signs; the unchanged degree leaves exactly one root in every bracket. The positive real-part tests at the finitely many sample points persist as well. Thus $C+\epsilon H$ gives a different $n$-site probability with precisely the prescribed phases there. This includes the empty-list obstruction when $n=1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=135), AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorems 3.22–3.23, (3.102)–(3.104), printed p. 123, for the finite positive Borel transform, its mass normalization and inversion from complex transform values. The phase-to-real-axis integral, range test, in-band obstruction and exact finite phase count are deductions here.
