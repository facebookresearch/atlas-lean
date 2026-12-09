# Euclidean half-wave local smoothing

For $n\ge2$, let $u$ solve the wave equation $(\partial_t^2-\Delta)u=0$ on $\mathbb R^n\times\mathbb R$ with $u(\cdot,0)=f_0$ and $\partial_tu(\cdot,0)=f_1$. Let $L^p_s(\mathbb R^n)$ be the Sobolev (Bessel potential) space of exponent $p$ with $s$ derivatives, and $\bar s_p=(n-1)\,|1/2-1/p|$, the loss of derivatives at a fixed time. The *local smoothing conjecture* asserts that for every $p$ with $\frac{2n}{n-1}\le p<\infty$, every $s\in\mathbb R$ and every $\sigma<1/p$,

$$\Big(\int_1^2\|u(\cdot,t)\|^p_{L^p_{s-\bar s_p+\sigma}(\mathbb R^n)}\,dt\Big)^{1/p}\le C\big(\|f_0\|_{L^p_s(\mathbb R^n)}+\|f_1\|_{L^p_{s-1}(\mathbb R^n)}\big),$$

with $C$ depending only on $n$, $p$, $s$ and $\sigma$.

## Expansion

A good expansion gives pages for the Bessel potential spaces $L^p_s(\mathbb R^n)$, the fixed-time loss $\bar s_p$ and the solution of the wave equation with data $(f_0,f_1)$. It gives each case the sources record its own page: the range $2(n+1)/(n-1)\le p<\infty$, which Beltran, Hickman and Sogge record as a consequence of Bourgain and Demeter's theorem (Section 1.1), and the case $n=2$, Guth, Wang and Zhang's Theorem 1.2, with the earlier ranges they recount, $p\ge74$ (Wolff) and $p\ge6$ (Bourgain and Demeter).

## Remarks

Beltran, Hickman and Sogge state the conjecture: "the *local smoothing conjecture* for the wave equation [38] asserts that in the euclidean case the estimate (1.3) should hold for all $\sigma<1/p$ in the larger range $\tfrac{2n}{n-1}\leq p<\infty$", reference [38] being Sogge's paper and (1.3) the inequality displayed above. Their Theorem 1.1 is (1.3) on compact manifolds for $\bar p_n\le p<\infty$, $\bar p_n=\tfrac{2(n+1)}{n-1}$, and they record that "One of the many consequences of the theorem of Bourgain–Demeter [8] is the analogue of Theorem 1.1 for the wave equation in $\mathbb{R}^{n}$".

Guth, Wang and Zhang prove the case $n=2$: "We prove a sharp square function estimate for the cone in $\mathbb{R}^{3}$ and consequently the local smoothing conjecture for the wave equation in $2+1$ dimensions". Their Theorem 1.2 reads "Suppose that $u(x,t)$ is a solution of the wave equation in $2+1$ dimensions, with initial data $u(x,0)=u_{0}(x)$ and $\partial_{t}u(x,0)=u_{1}(x)$. Then for any $p\geq 4$, and any $\alpha>\frac{1}{2}-\frac{2}{p}$, $\|u\|_{L^{p}(\mathbb{R}^{2}\times[1,2])}\leq C_{\alpha}\left(\|u_{0}\|_{p,\alpha}+\|u_{1}\|_{p,-1+\alpha}\right)$." They recount that "In [26], Wolff proved the local smoothing conjecture for $p\geq 74$ in the full range", and that Bourgain and Demeter's sharp decoupling estimate for the cone proved "the local smoothing conjecture in $2+1$ dimensions for $p\geq 6$ in the full range of $\alpha$".

A 2026 preprint claims a proof of the conjecture in every dimension: OpenAI, "Local smoothing for the Euclidean wave equation" (25 October 2026), whose abstract reads "We prove Sogge’s local smoothing conjecture for the Euclidean wave equation in every spatial dimension at least two". Its Theorem 1.1 claims, for $n\ge2$, $2\le p<\infty$ and $\epsilon>0$, the bound $\|U(t)f\|_{L^p(\mathbb R^n\times[1,2])}\le C\|J^{s_+(p)+\epsilon}f\|_{L^p(\mathbb R^n)}$ for the half-wave propagator $U(t)=e^{-it\sqrt{-\Delta}}$, with $J=(1-\Delta)^{1/2}$ and $s_+(p)=\max(0,(n-1)/2-n/p)$; its Theorem 1.2 claims a bound on one frequency annulus at $p=2n/(n-1)$ with a logarithmic loss, and its Corollary 7.1 a logarithmic Sobolev form of Theorem 1.1. An earlier preprint by OpenAI is titled "Critical local smoothing for the three-dimensional wave equation" (24 September 2026). The sources are unrefereed preprints.

## Sources

- David Beltran, Jonathan Hickman and Christopher D. Sogge, "Variable coefficient Wolff-type inequalities and sharp local smoothing estimates for wave equations on manifolds", Analysis & PDE 13 (2020), no. 2, 403–433, <https://doi.org/10.2140/apde.2020.13.403>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1801.06910v2.
- David Beltran, Jonathan Hickman and Christopher D. Sogge, "Variable coefficient Wolff-type inequalities and sharp local smoothing estimates for wave equations on manifolds", arXiv:1801.06910v2 (2019): Section 1.1 and its footnote 4, (1.3) and Theorem 1.1, <https://arxiv.org/abs/1801.06910v2>.
- Larry Guth, Hong Wang and Ruixiang Zhang, "A sharp square function estimate for the cone in $\mathbb R^3$", Annals of Mathematics 192 (2020), no. 2, 551–581, <https://doi.org/10.4007/annals.2020.192.2.6>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1909.10693v4.
- Larry Guth, Hong Wang and Ruixiang Zhang, "A sharp square function estimate for the cone in $\mathbb R^3$", arXiv:1909.10693v4 (2020): abstract and Section 1.1, Theorem 1.2, <https://arxiv.org/abs/1909.10693v4>.
- OpenAI, "Local smoothing for the Euclidean wave equation", manuscript dated 25 October 2026, Abstract, Theorems 1.1 and 1.2 and Corollary 7.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf>. The source is an unrefereed preprint.
- OpenAI, "Critical local smoothing for the three-dimensional wave equation", manuscript dated 24 September 2026, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-local-smoothing-for-the-three-dimensional-wave-equation-September-24-2026/paper.pdf>. The source is an unrefereed preprint.
