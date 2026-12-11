# Spherical extension in the strict mixed-norm range

Tao, Vargas and Vega state the restriction conjecture for pieces of elliptic hypersurfaces (Section 2). They "Fix $n\geq 2$ and $A>0$, and let $Q$ be the cube $[-1,1]^{n-1}$ in $\mathbb R^{n-1}$", and call a phase function $\Phi:Q\to\mathbb R$ elliptic when "$\|\partial^{\alpha}\Phi\|_{\infty}\leq A$ for all $0\leq|\alpha|\leq N$, where $N$ is a large constant", "$\Phi(0)=\nabla\Phi(0)=0$", and "For all $x\in Q$, the eigenvalues of the Hessian $\Phi_{x_{i}x_{j}}(x)$ all lie in $[1-\epsilon_{0},1+\epsilon_{0}]$, where $\epsilon_{0}>0$ is a small constant." For such $\Phi$ they define

$$\Re^{*}f(\underline{x},x_{n})=\int_{Q}e^{-2\pi i(\underline{x}\cdot y+x_{n}\Phi(y))}f(y)\ dy,$$

"an adjoint restriction operator associated to the surface $\{(y,\Phi(y)):y\in Q\}$", and "For $0<p,q\leq\infty$, we use $R^{*}(p\to q)$ to denote the estimate $\|\Re^{*}f\|_{q}\lesssim\|f\|_{p}$ for all test functions $f$, with the constant depending only on $n$ and $A$." The *restriction conjecture*, their Conjecture 2.1, states that "$R^{*}(p\to q)$ holds whenever $q>\frac{2n}{n-1}$ and $p^{\prime}\leq\frac{n-1}{n+1}q$."

## Expansion

A good expansion gives pages for an elliptic phase function on $Q=[-1,1]^{n-1}$, the adjoint restriction operator $\Re^*$ and the estimate $R^*(p\to q)$, following Tao, Vargas and Vega (Section 2). It gives each case the sources record its own page: the necessity of the two conditions, which Tao, Vargas and Vega call well known; the case $n=2$ (Carleson and Sjölin); the Tomas–Stein estimate $R^*(2\to\frac{2(n+1)}{n-1})$; and Guth's bound in $\mathbb R^3$ for exponents $q>3.25$ with $p=\infty$ (Theorem 0.1). It also gives a page to the decomposition of the unit sphere into finitely many graphs of such phases, which Tao, Vargas and Vega state in Section 2.

## Remarks

Tao, Vargas and Vega add: "These conditions are well known to be best possible (see e.g. [26]). This conjecture has been verified for $n=2$ [7], but remains open in higher dimensions." Reference [7] is Carleson and Sjölin. Their Section 2 notes that "any smooth compact convex surface can be decomposed into finitely many graphs whose graphing function (after an affine transformation) obeys the above properties. In particular, the unit sphere can be decomposed in this manner." They add that "The classical theorem of Tomas and Stein states that $R^{*}(2\to\frac{2(n+1)}{n-1})=R^{*}_{s}(\frac{2(n+1)}{n-1})$ for any $n\geq 2$".

For $n=3$, Guth writes: "If $S$ is a smooth compact surface in $\mathbb{R}^3$ with strictly positive second fundamental form, and $E_S$ is the corresponding extension operator, then we prove that for all $p > 3.25$, $\| E_S f\|_{L^p(\mathbb{R}^3)} \le C(p,S) \| f \|_{L^\infty(S)}$." (Abstract). He notes that "Stein’s restriction conjecture [St] says that such a bound should hold for all $p>3$".

A 2026 preprint claims restriction estimates for the sphere: OpenAI, "Local smoothing for the Euclidean wave equation" (25 October 2026), whose abstract reads "We obtain Fourier restriction estimates for the sphere, the compact paraboloid, and the truncated cone throughout the interior of the conjectured range". For the extension operator of the unit sphere, $Eg(X)=\int_{S^{n-1}}e^{iX\cdot\omega}g(\omega)\,d\sigma(\omega)$ (Section 9), its Corollary 9.3 claims $\|Eg\|_{L^b(\mathbb R^n)}\lesssim\|g\|_{L^a(S^{n-1})}$ for $1<a\le\infty$ and $b<\infty$ with $b>\frac{2n}{n-1}$ and $b>\frac{n+1}{n-1}a'$. The source is an unrefereed preprint.

## Sources

- Terence Tao, Ana Vargas and Luis Vega, "A bilinear approach to the restriction and Kakeya conjectures", Journal of the American Mathematical Society 11 (1998), no. 4, 967–1000, <https://doi.org/10.1090/S0894-0347-98-00278-1>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:math/9807163v1.
- Terence Tao, Ana Vargas and Luis Vega, "A bilinear approach to the restriction and Kakeya conjectures", arXiv:math/9807163v1 (1998): Section 2, Conjecture 2.1, <https://arxiv.org/abs/math/9807163v1>.
- Larry Guth, "A restriction estimate using polynomial partitioning", Journal of the American Mathematical Society 29 (2016), no. 2, 371–413, <https://doi.org/10.1090/jams827>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1407.1916v3.
- Larry Guth, "A restriction estimate using polynomial partitioning", arXiv:1407.1916v3 (2015): Abstract and Theorem 0.1, <https://arxiv.org/abs/1407.1916v3>.
- OpenAI, "Local smoothing for the Euclidean wave equation", manuscript dated 25 October 2026, Abstract, Section 9 and Corollary 9.3, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf>. The source is an unrefereed preprint.
