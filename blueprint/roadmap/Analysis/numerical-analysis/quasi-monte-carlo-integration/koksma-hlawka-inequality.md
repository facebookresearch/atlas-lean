# Koksma–Hlawka inequality

This node is still to be broken down. It covers the deterministic error bound of quasi-Monte Carlo integration.

**Variation.** For $k \ge 1$, $g : [0,1]^k \to \mathbb{R}$ and a subinterval $R = \prod_{j=1}^k [\alpha_j,\beta_j]$, let $\Delta(g;R)$ be the alternating sum over the vertices of $R$: the vertex taking $\beta_j$ in coordinates $j\in e$ and $\alpha_j$ in the others has sign $(-1)^{k-|e|}$. Adjacent vertices have opposite signs. The *Vitali variation* is

$$V_{\mathrm{Vit}}(g)=\sup_{\mathcal P}\sum_{R\in\mathcal P}|\Delta(g;R)|,$$

the supremum over finite partitions of $[0,1]^k$ into subintervals (boxes with disjoint interiors).

For $f : [0,1]^d \to \mathbb{R}$ and nonempty $u \subseteq \{1,\dots,d\}$, let $f_{\mathbf 1,u}$ be the restriction with coordinates outside $u$ fixed at $1$. The *Hardy–Krause variation*, anchored at $\mathbf 1$, is

$$V_{\mathrm{HK}}(f)=\sum_{\emptyset\ne u\subseteq\{1,\dots,d\}}V_{\mathrm{Vit}}(f_{\mathbf 1,u})\in[0,\infty].$$

**Theorem** (Koksma–Hlawka). Let $d,n\ge1$, let $f:[0,1]^d\to\mathbb R$ be Riemann integrable with $V_{\mathrm{HK}}(f)<\infty$, and let $x_1,\dots,x_n\in[0,1)^d$. Then

$$\left|\frac1n\sum_{i=1}^n f(x_i)-\int_{[0,1]^d}f(x)\,dx\right|\le D_n^*(x_1,\dots,x_n)\,V_{\mathrm{HK}}(f),$$

where $D_n^*$ is the [star discrepancy](star-discrepancy.md) defined using half-open anchored boxes. The half-open domain for the quadrature points matches this convention.

The bound is sharp: for any $x_1,\dots,x_n\in[0,1)^d$ and $\varepsilon>0$, there exists an infinitely differentiable $f$ on $[0,1]^d$ with $V_{\mathrm{HK}}(f)=1$ and integration error greater than $D_n^* - \varepsilon$ (Niederreiter, Theorem 2.12).

For a fixed Riemann-integrable integrand of finite Hardy–Krause variation, applying the inequality to a low-discrepancy sequence in $[0,1)^d$ gives integration error $O(n^{-1}(\log n)^d)$. Thus, when the integrand is fixed, the inequality motivates the search for point sets of small star discrepancy.

## Expansion

A good expansion has the following pages. (1) The Vitali and Hardy–Krause definitions, including $V_{\mathrm{Vit}}(g)=\int_{[0,1]^k}|\partial^k g/\partial u_1\cdots\partial u_k|\,du$ when the indicated mixed derivative is continuous (Niederreiter, (2.5)). (2) The one-dimensional identity $\int_0^1 f-\frac1n\sum_i f(x_i)=\int_0^1\Delta(y)f'(y)\,dy$, where $\Delta(y)=n^{-1}\#\{i:x_i\le y\}-y$, for $f$ satisfying $f(x)=f(1)-\int_x^1 f'(y)\,dy$ (Dick, Kuo and Sloan, §3.1). (3) The Hlawka–Zaremba identity for functions with continuous mixed first partial derivatives, expressing integration error by integrals of local discrepancy against derivatives of the anchored restrictions (their §3.5), and the extension to bounded Hardy–Krause variation. A proof of that extension needs the proof source identified by Niederreiter, p. 22, checked for its precise hypotheses and locators. (4) The sharpness statement, with the proof of Niederreiter's Theorem 2.12.

## Depends on

- [Star discrepancy](star-discrepancy.md)

## Proof depends on

- [Star discrepancy](star-discrepancy.md)

## Sources

- H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional Conference Series in Applied Mathematics 63, SIAM, Philadelphia, 1992: §2.2, p. 19, Vitali and Hardy–Krause variation and (2.5); p. 20, Theorem 2.11 (Koksma–Hlawka, points in $[0,1)^d$) and Theorem 2.12 (sharpness, with proof); p. 22, proof references for Theorem 2.11.
- J. Dick, F. Y. Kuo and I. H. Sloan, High-dimensional integration: the quasi-Monte Carlo way, *Acta Numerica* 22 (2013), 133–288, author copy <https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf>: §3.1, (3.1)–(3.3), the one-dimensional error identity; §3.5, the Hlawka–Zaremba identity and classical Koksma–Hlawka inequality (3.15)–(3.16); §3.6, historical attribution.
