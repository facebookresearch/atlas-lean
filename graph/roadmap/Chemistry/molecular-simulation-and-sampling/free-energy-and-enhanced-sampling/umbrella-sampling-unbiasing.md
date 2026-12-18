# Umbrella Sampling Reweighting Identity

Canonical averages can be recovered exactly from a simulation with an added biasing potential by reweighting with the exponential of the bias, and for a bias depending only on a collective variable the unbiased free-energy profile is the biased profile minus the bias, up to a constant.

Let $(X,m)$ be a measure space, $\beta>0$, $U:X\to\mathbb{R}$ measurable with $Q_U=\int_Xe^{-\beta U}dm\in(0,\infty)$, and $W:X\to\mathbb{R}$ measurable with $Q_{U+W}=\int_Xe^{-\beta(U+W)}dm\in(0,\infty)$. Write $\langle\cdot\rangle_U$ and $\langle\cdot\rangle_{U+W}$ for the canonical averages.

(a) For every measurable $\varphi$ with $\langle|\varphi|\rangle_U < \infty$, the function $\varphi e^{\beta W}$ is integrable under the biased ensemble and

$$
\langle\varphi\rangle_U=\frac{\langle\varphi\,e^{\beta W}\rangle_{U+W}}{\langle e^{\beta W}\rangle_{U+W}},\qquad \langle e^{\beta W}\rangle_{U+W}=\frac{Q_U}{Q_{U+W}}.
$$

(b) Let $\xi:X\to\mathbb{R}$ be measurable and $W=w\circ\xi$ with $w:\mathbb{R}\to\mathbb{R}$ measurable. Let $p$ and $p_b$ be densities, with respect to Lebesgue measure, of the law of $\xi$ under $\langle\cdot\rangle_U$ and $\langle\cdot\rangle_{U+W}$, and define $F(s)=-\beta^{-1}\log p(s)$ and $F_b(s)=-\beta^{-1}\log p_b(s)$ where positive. Then $p_b(s)=p(s)e^{-\beta w(s)}Q_U/Q_{U+W}$, so on $\{p>0\}$

$$
F(s)=F_b(s)-w(s)+\beta^{-1}\log\frac{Q_U}{Q_{U+W}}.
$$

(c) Umbrella integration. Let $w_1,\dots,w_K$ be such biases, differentiable, with biased densities $p_i$ that are positive and differentiable at $s$. Then each window gives $F'(s)=-\beta^{-1}(\log p_i)'(s)-w_i'(s)$, and for any weights $\rho_i(s)\ge0$ with $\sum_i\rho_i(s)=1$, such as $\rho_i=N_ip_i/\sum_jN_jp_j$, one has $F'(s)=\sum_i\rho_i(s)\big(-\beta^{-1}(\log p_i)'(s)-w_i'(s)\big)$. If $p_i$ is the Gaussian density with mean $\bar s_i$ and variance $\sigma_i^2>0$, the window term equals $\beta^{-1}(s-\bar s_i)/\sigma_i^2-w_i'(s)$, the Kastner-Thiel formula.

## Context

Umbrella sampling is the classical method for computing free-energy barriers by flattening them with a bias; this identity is what makes the unbiased profile recoverable exactly, and umbrella integration combines windows through mean forces instead of histogram overlaps.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (a), $\int|\varphi|e^{\beta W}e^{-\beta(U+W)}dm=Q_U\langle|\varphi|\rangle_U < \infty$, and the identity follows by writing both biased averages as integrals against $e^{-\beta U}$ divided by $Q_{U+W}$. For (b), apply (a) to $\varphi=\mathbf 1_{\{\xi\in B\}}$ for Borel sets $B$ and identify densities by uniqueness of Radon-Nikodym derivatives. For (c), differentiate (b) for each window; the window terms all equal $F'(s)$, so any convex combination does, and the Gaussian case is a direct computation of $(\log p_i)'$. The prerequisites are change of measure for integrals, pushforward measures with densities, and uniqueness of Radon-Nikodym derivatives up to null sets.

## Sources

- G. M. Torrie, J. P. Valleau, Nonphysical sampling distributions in Monte Carlo free-energy estimation: Umbrella sampling, J. Comput. Phys. 23 (1977) 187-199. [doi:10.1016/0021-9991(77)90121-8](https://doi.org/10.1016/0021-9991%2877%2990121-8)
- J. Kastner, W. Thiel, Bridging the gap between thermodynamic integration and umbrella sampling provides a novel analysis method: Umbrella integration, J. Chem. Phys. 123 (2005) 144104. [doi:10.1063/1.2052648](https://doi.org/10.1063/1.2052648)
