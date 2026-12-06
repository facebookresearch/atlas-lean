# Spherical extension in the strict mixed-norm range

Let $n\ge2$, let $\sigma$ be surface measure on the unit sphere $S^{n-1}\subset\mathbb R^n$, and for $g\in L^p(S^{n-1},\sigma)$ let

$$Eg(x)=\int_{S^{n-1}}e^{ix\cdot\omega}g(\omega)\,d\sigma(\omega)$$

be its extension. The *restriction conjecture* for the sphere asserts that $\|Eg\|_{L^q(\mathbb R^n)}\le C\|g\|_{L^p(S^{n-1})}$ whenever

$$q>\frac{2n}{n-1}\quad\text{and}\quad p'\le\frac{n-1}{n+1}\,q,$$

where $p'$ is the exponent conjugate to $p$ and $C$ depends only on $n$, $p$ and $q$.

## Remarks

Tao, Vargas and Vega state the conjecture for the adjoint restriction operator $\Re^*$ of a compact piece $\{(y,\Phi(y)):y\in Q\}$ of an elliptic hypersurface, writing $R^*(p\to q)$ for the estimate $\|\Re^*f\|_q\lesssim\|f\|_p$: "The (sharp) restriction conjecture states that Conjecture 2.1. $R^{*}(p\to q)$ holds whenever $q>\frac{2n}{n-1}$ and $p^{\prime}\leq\frac{n-1}{n+1}q$. These conditions are well known to be best possible (see e.g. [26]). This conjecture has been verified for $n=2$ [7], but remains open in higher dimensions." Reference [7] is Carleson and Sjölin. Their Section 2 notes that "any smooth compact convex surface can be decomposed into finitely many graphs whose graphing function (after an affine transformation) obeys the above properties. In particular, the unit sphere can be decomposed in this manner." They add that "The classical theorem of Tomas and Stein states that $R^{*}(2\to\frac{2(n+1)}{n-1})=R^{*}_{s}(\frac{2(n+1)}{n-1})$ for any $n\geq 2$".

For $n=3$ and bounded data, Guth proves $\|Eg\|_{L^q(\mathbb R^3)}\lesssim\|g\|_{L^\infty}$ "for all $p>3.25$" (his $p$ is the $q$ above), and notes that "Stein’s restriction conjecture [St] says that such a bound should hold for all $p>3$".

A 2026 preprint claims the conjecture with a strict second inequality: OpenAI, "Local smoothing for the Euclidean wave equation" (25 October 2026), whose abstract reads "We obtain Fourier restriction estimates for the sphere, the compact paraboloid, and the truncated cone throughout the interior of the conjectured range"; its Corollary 9.3 claims $\|Eg\|_{L^b(\mathbb R^n)}\lesssim\|g\|_{L^a(S^{n-1})}$ for $1<a\le\infty$ and $b<\infty$ with $b>\frac{2n}{n-1}$ and $b>\frac{n+1}{n-1}a'$. The source is an unrefereed preprint.

## Sources

- Terence Tao, Ana Vargas and Luis Vega, "A bilinear approach to the restriction and Kakeya conjectures", Journal of the American Mathematical Society 11 (1998), no. 4, 967–1000, <https://doi.org/10.1090/S0894-0347-98-00278-1>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:math/9807163v1.
- Terence Tao, Ana Vargas and Luis Vega, "A bilinear approach to the restriction and Kakeya conjectures", arXiv:math/9807163v1 (1998): Section 2, Conjecture 2.1, <https://arxiv.org/abs/math/9807163v1>.
- Larry Guth, "A restriction estimate using polynomial partitioning", Journal of the American Mathematical Society 29 (2016), no. 2, 371–413, <https://doi.org/10.1090/jams827>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1407.1916v3.
- Larry Guth, "A restriction estimate using polynomial partitioning", arXiv:1407.1916v3 (2015): Theorem 0.1, <https://arxiv.org/abs/1407.1916v3>.
