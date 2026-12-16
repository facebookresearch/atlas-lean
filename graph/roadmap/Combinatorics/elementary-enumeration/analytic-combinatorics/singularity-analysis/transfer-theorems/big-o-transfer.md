# Big-O transfer in a Delta domain

Let $F$ be holomorphic on a Delta domain $D$ at $1$, and fix real $a,b$. Suppose that

$$F(w)=O\Bigl((1-w)^{-a}\Bigl(\log\frac{1}{1-w}\Bigr)^{b}\Bigr)\qquad(w\longrightarrow 1,\ w\in D),$$

with principal branches. Then $[w^n]F(w)=O(n^{a-1}(\log n)^b)$ as $n\to\infty$, for ordinary Taylor coefficients at $0$.

## Depends on

- [Delta domains](delta-domain.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof depends on

- [Local contour bounds for Delta transfer](local-transfer-contour-bound.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Proof outline

Since $a$ and $b$ are real, the comparison function has modulus $r^{-a}|\log(1/(1-w))|^{b}$ with $r=|1-w|$, and $|\log(1/(1-w))|/\log(1/r)\to1$ in $D$ because the imaginary part stays below $\pi$; so the hypothesis gives a constant $K$ and a radius $\delta_0<1/2$ with $|F(w)|\le K\,r^{-a}(\log(1/r))^b$ for $w\in D$ and $0<r<\delta_0$, the form the local contour bound uses. The rest follows Flajolet and Sedgewick's proof of Theorem VI.3(i), with the logarithmic factor carried as in Flajolet and Odlyzko's proof of their Theorem 2. Apply Cauchy's coefficient formula on a contour inside $D$ made of the small circle $|w-1|=1/n$ outside an angle $\theta$ between the angle of $D$ and $\pi/2$, the two segments $\arg(w-1)=\pm\theta$ and an outer circle $|w|=R'$, with $R'>1$ less than the radius of $D$. On the small circle and the parts of the segments with $|w-1|\le\delta_0$, the local contour bound makes the contribution at most $K$ times a constant times $n^{a-1}(\log n)^b$. On the rest of the segments $|w|\ge1+\delta_0\cos\theta$, and $F$ is bounded on these pieces and on the outer circle, which lie in a compact subset of $D$ away from $1$; so they contribute $O\bigl((1+\delta_0\cos\theta)^{-n}+R'^{-n}\bigr)$, which is exponentially small.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, Theorem VI.3(i) and its proof, pp. 390–392](https://ac.cs.princeton.edu/home/AC.pdf); [authors’ errata, p. 391, side-integral factor and kernel exponent](https://ac.cs.princeton.edu/errata).
- Philippe Flajolet and Andrew Odlyzko, “Singularity analysis of generating functions”, *SIAM Journal on Discrete Mathematics* 3(2) (1990), 216–240, [§2, Theorem 1 and its proof, pp. 220–222; §3, Theorem 2 and its proof, pp. 225–227](https://doi.org/10.1137/0403019) (version read: the scan of the published article on Flajolet’s publication page).
