# Little-o transfer in a Delta domain

Let $F$ be holomorphic on a Delta domain $D$ at $1$, and fix real $a,b$. Suppose that

$$F(w)=o\Bigl((1-w)^{-a}\Bigl(\log\frac{1}{1-w}\Bigr)^{b}\Bigr)\qquad(w\longrightarrow 1,\ w\in D),$$

with principal branches. Then $[w^n]F(w)=o(n^{a-1}(\log n)^b)$ as $n\to\infty$, for ordinary Taylor coefficients at $0$.

## Depends on

- [Delta domains](delta-domain.md)
- [Wiman Taylor coefficient](../../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Local contour bounds for Delta transfer](local-transfer-contour-bound.md)
- [Kernel tail on a rectilinear part of the Delta contour](rectilinear-contour-kernel-tail.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [ML estimate for contour integrals](../../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Proof outline

Since $a$ and $b$ are real, the comparison function has modulus $r^{-a}|\log(1/(1-w))|^{b}$ with $r=|1-w|$, and $|\log(1/(1-w))|/\log(1/r)\to1$ in $D$ because the imaginary part stays below $\pi$; so the hypothesis gives, for each $\epsilon>0$, $|F(w)|<\epsilon\,r^{-a}(\log(1/r))^b$ near $1$ in $D$, the form the local contour bound uses. The rest follows Flajolet and Odlyzko's proof of their Corollary 1, which their Corollary 4 extends to logarithmic factors. Fix $\epsilon>0$ and choose $\delta(\epsilon)>0$ with $|F(w)|<\epsilon\,r^{-a}(\log(1/r))^b$ for $w\in D$ and $r=|1-w|<\delta(\epsilon)$; the hypothesis also gives a constant $K$ with $|F(w)|\le K r^{-a}(\log(1/r))^b$ near $1$ in $D$. Apply Cauchy's coefficient formula on a contour inside $D$ made of the small circle $|w-1|=1/n$ outside an angle $\phi$ between the angle of $D$ and $\pi/2$, the two segments $\arg(w-1)=\pm\phi$ and the outer circle $|w|=1+\eta$, with $\eta$ small. For large $n$, the small circle and the parts of the segments with $|w-1|\le(\log n)^2/n$ lie in the region where $|F|$ is below $\epsilon$ times the weight, so the local contour bound makes their contribution $\epsilon\,O(n^{a-1}(\log n)^b)$. On the rest of the segments, $|F|$ is at most $K$ times the weight, and after the change of variable $w=1+e^{\pm i\phi}t/n$ the kernel tail from $t=(\log n)^2$ is below $n^{-2}$; with a logarithmic factor, the logarithm on that part is bounded by a power of $n$, as in Flajolet and Odlyzko's proof of their Theorem 2. The outer circle contributes $O((1+\eta)^{-n})$. Letting $\epsilon\to0$ gives the claim.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, Theorem VI.3(ii), p. 390 and proof, p. 392](https://ac.cs.princeton.edu/home/AC.pdf); [authors’ errata, p. 391, side-integral factor and kernel exponent](https://ac.cs.princeton.edu/errata).
- Philippe Flajolet and Andrew Odlyzko, “Singularity analysis of generating functions”, *SIAM Journal on Discrete Mathematics* 3(2) (1990), 216–240, [§2, Theorem 1 and Fig. 1, pp. 220–222; Corollary 1 and its proof, pp. 223–224; proof of Theorem 2, Eqs. (3.6)–(3.8), p. 226; Corollary 4, p. 227](https://doi.org/10.1137/0403019) (version read: the scan of the published article on Flajolet’s publication page).
