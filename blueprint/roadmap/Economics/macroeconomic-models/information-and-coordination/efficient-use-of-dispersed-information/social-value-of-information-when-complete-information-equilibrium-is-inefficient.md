# Social value of information when the complete-information equilibrium is inefficient

In a [quadratic economy with dispersed information](quadratic-economy-with-dispersed-information.md), let $\kappa = \kappa_0 + \kappa_1\theta$ and $\alpha$ be the
complete-information equilibrium and the equilibrium degree of coordination, and $\kappa^* = \kappa^*_0 + \kappa^*_1\theta$ and $\alpha^*$ the first-best allocation
and the optimal degree of coordination, with $\alpha, \alpha^* < 1$. Write accuracy $\sigma^{-2} = \sigma_x^{-2} + \sigma_z^{-2}$, commonality
$\delta = \sigma_z^{-2}/\sigma^{-2} \in (0, 1)$, $c = 1 - \alpha + \alpha\delta$, and

$$\varphi = \frac{\kappa^*_1 - \kappa_1}{\kappa_1}\qquad\text{(the slope of the efficiency gap } \kappa^* - \kappa \text{ relative to } \kappa\text{)}.$$

Welfare is ex ante utility $\mathbb{E}u$ in the linear equilibrium.

1. $\mathbb{E}u = \mathbb{E}W(\kappa, 0, \theta) - L$, where $\mathbb{E}W(\kappa, 0, \theta)$ does not depend on information and, with $b = |W_{\sigma\sigma}|$,

    $$L = -\operatorname{Cov}\bigl(K - \kappa, W_K(\kappa, 0, \theta)\bigr) + \frac{|W_{KK}|}{2}\operatorname{Var}(K - \kappa) + \frac{|W_{\sigma\sigma}|}{2}\operatorname{Var}(k - K) = \frac{b\,\kappa_1^2\sigma^2}{2}\,h(\delta),$$

    $$h(\delta) = \frac{2(1 - \alpha^*)\varphi}{c} + \frac{(1 - \alpha^*)\delta + (1 - \alpha)^2(1 - \delta)}{c^2} .$$

2. *Accuracy.* Let

    $$\bar\varphi' = \max\Bigl\{-\tfrac12,\ -\frac{1 - \alpha}{2(1 - \alpha^*)}\Bigr\},\qquad \underline\varphi' = \min\Bigl\{-\tfrac12,\ -\frac{1 - \alpha}{2(1 - \alpha^*)}\Bigr\},$$

    so $\underline\varphi' \le \bar\varphi' < 0$. Welfare strictly increases with $\sigma^{-2}$ for all $(\sigma, \delta)$ if $\varphi > \bar\varphi'$, and strictly decreases with $\sigma^{-2}$ for all
    $(\sigma, \delta)$ if $\varphi < \underline\varphi'$.

3. *Commonality.*
    - If $\alpha = 0$, welfare strictly increases with $\delta$ if $\alpha^* > 0$, strictly decreases if $\alpha^* < 0$, and is independent of $\varphi$.
    - If $\alpha \ne 0$, let $R_0 = \dfrac{\alpha^2 - \alpha^*}{2\alpha(1 - \alpha^*)}$,

$$R_1 = \dfrac{(1 - \alpha^*)(1 - 2\alpha) - (1 - \alpha)^2}{2\alpha(1 - \alpha^*)},$$

$\underline\varphi = \min\{R_0, R_1\}$ and $\bar\varphi = \max\{R_0, R_1\}$. If $\alpha > 0$: welfare strictly increases with $\delta$ for all $(\sigma, \delta)$ if $\varphi > \bar\varphi$,
     and only if $\varphi \ge \bar\varphi$; it strictly decreases for all $(\sigma, \delta)$ if $\varphi < \underline\varphi$, and only if $\varphi \le \underline\varphi$. If $\alpha < 0$, the same
     holds with "increases" and "decreases" exchanged.

4. *Precisions.* There are $\Phi_- \le \Phi_+$ such that for $\varphi > \Phi_+$ welfare strictly increases with both $\sigma_x^{-2}$ and $\sigma_z^{-2}$ at every information
    structure, and for $\varphi < \Phi_-$ it strictly decreases with both.

*Proof.* Part 1. Integrating over $x$ for given $(\theta, y)$ gives $\mathbb{E}[U \mid \theta, y] = W(K, \sigma_k, \theta)$ with

$$W(K, \sigma, \theta) = U(K, K, \sigma, \theta) + \frac12U_{kk}\sigma^2 ,$$

because $\mathbb{E}[k - K \mid \theta, y] = 0$. $W$ is quadratic, with $W_\sigma(\cdot, 0, \cdot) = 0$ and $W_{K\sigma} = 0$, so expanding exactly around $(\kappa, 0, \theta)$,

$$\mathbb{E}u = \mathbb{E}W(\kappa, 0, \theta) + \mathbb{E}\bigl[W_K(\kappa, 0, \theta)(K - \kappa)\bigr] + \frac{W_{KK}}{2}\mathbb{E}(K - \kappa)^2 + \frac{W_{\sigma\sigma}}{2}\mathbb{E}\sigma_k^2 .$$

Since $K - \kappa = \kappa_1\gamma(z - \theta)$ has mean zero, the middle term is the covariance, and $\mathbb{E}\sigma_k^2 = \operatorname{Var}(k - K)$. As $W_K(\kappa^*, 0, \theta) = 0$,
$W_K(\kappa, 0, \theta) = W_{KK}(\kappa - \kappa^*)$. Also

$$\kappa^* - \kappa = (\kappa_0^* - \kappa_0) + \varphi(\kappa - \kappa_0) .$$

So

$$\operatorname{Cov}(K - \kappa, W_K) = |W_{KK}|\,\varphi\,v,\qquad v = \operatorname{Cov}(K - \kappa, \kappa) = \kappa_1^2\gamma\operatorname{Cov}(z - \theta, \theta) = -\kappa_1^2\gamma\sigma_z^2 = -\frac{\kappa_1^2\sigma^2}{c},$$

using

$$\operatorname{Cov}(z - \theta, \theta) = -(1 - \lambda)\sigma_\theta^2 = -\sigma_z^2,$$

$\gamma = \delta/c$ and $\sigma_z^2 = \sigma^2/\delta$. The variance terms are those of
[social value of information when the equilibrium is efficient on average](social-value-of-information-when-equilibrium-is-efficient-on-average.md).
Substituting $|W_{KK}| = b(1 - \alpha^*)$ gives $h$.

Part 2. For given $\delta$, $L$ is $\sigma^2$ times $\frac b2\kappa_1^2h(\delta)$, so welfare increases with accuracy if and only if $h(\delta) > 0$, that is
$g(\delta) = c^2h(\delta) > 0$. Here

$$g(\delta) = 2(1 - \alpha^*)\varphi c + (1 - \alpha^*)\delta + (1 - \alpha)^2(1 - \delta)$$

is affine in $\delta$, with
$g(0) = (1 - \alpha)\bigl[2(1 - \alpha^*)\varphi + 1 - \alpha\bigr]$ and $g(1) = (1 - \alpha^*)(2\varphi + 1)$. An affine function is positive on $(0, 1)$ when both endpoint
values are nonnegative and not both zero, and negative when both are nonpositive and not both zero. $g(0) \ge 0 \iff \varphi \ge -\frac{1 - \alpha}{2(1 - \alpha^*)}$ and
$g(1) \ge 0 \iff \varphi \ge -\frac12$.

Part 3. Differentiating, $h'(\delta) = q(\delta)/c^3$ with $q(\delta) = -2\alpha(1 - \alpha^*)\varphi c + s(\delta)$ and

$$s(\delta) = (1 - \alpha^*)(1 - \alpha - \alpha\delta) - (1 - \alpha)^2(1 + \alpha - \alpha\delta).$$

Welfare increases with $\delta$ where $q < 0$.

- If $\alpha = 0$, then $c = 1$ and $q = s = -\alpha^*$.
- If $\alpha > 0$, then

$$q(\delta) < 0 \iff \varphi > R(\delta) := s(\delta)/(2\alpha(1 - \alpha^*)c(\delta)).$$

If $\alpha < 0$, the inequality reverses.

- $R$ is a ratio of affine functions with $c > 0$ on $[0, 1]$, so it is monotone on $[0, 1]$. Its range over $(0, 1)$ lies between $R(0) = R_0$ and $R(1) = R_1$,
    using $s(0) = (1 - \alpha)(\alpha^2 - \alpha^*)$, $c(0) = 1 - \alpha$, $c(1) = 1$ and $s(1) = (1 - \alpha^*)(1 - 2\alpha) - (1 - \alpha)^2$.

- "For all $\delta \in (0, 1)$" is therefore implied by the strict inequality against the farther endpoint, and implies the weak one.

Part 4. With the other precision fixed,

$$\partial\sigma^2/\partial\sigma_z^{-2} = \partial\sigma^2/\partial\sigma_x^{-2} = -\sigma^4,$$

$\partial\delta/\partial\sigma_z^{-2} = (1 - \delta)\sigma^2$
and $\partial\delta/\partial\sigma_x^{-2} = -\delta\sigma^2$. Hence

$$\frac{\partial L}{\partial\sigma_z^{-2}} = \frac b2\kappa_1^2\sigma^4\bigl[-h + (1 - \delta)h'\bigr],\qquad \frac{\partial L}{\partial\sigma_x^{-2}} = \frac b2\kappa_1^2\sigma^4\bigl[-h - \delta h'\bigr] .$$

The $\varphi$-terms of $h - (1 - \delta)h'$ and $h + \delta h'$ are

$$2(1 - \alpha^*)\varphi\,(c + \alpha(1 - \delta))/c^2 = 2(1 - \alpha^*)\varphi/c^2$$

and
$2(1 - \alpha^*)\varphi(1 - \alpha)/c^2$. Both have the sign of $\varphi$ and are bounded away from zero relative to $|\varphi|$ on $[0, 1]$. The remaining terms are
bounded on $[0, 1]$. So both brackets are negative for $\varphi$ large and positive for $\varphi$ very negative, uniformly in $\delta$. $\square$

The source states these as its Propositions 8 and 9 and Corollary 5, with the thresholds given in its Appendix (proof of Propositions 8 and 9, Step 3).
The proofs are this page's own.

## Depends on

- [Efficient allocation under dispersed information](efficient-use-of-dispersed-information.md)
- [Social value of information when the equilibrium is efficient on average](social-value-of-information-when-equilibrium-is-efficient-on-average.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>:
    - Section 5.5, equations (15)–(16), Propositions 8 and 9, Corollary 5 and footnote 13 (printed pp.1120–1123);
    - the Appendix proofs (printed pp.1137–1140).
