# Age and size of firms with an exit barrier

Let $\mu \in \mathbb{R}$, $\sigma > 0$, $\eta > 0$ and $b < x$. Log size $s$ of a firm follows a Brownian motion with drift $\mu$ and diffusion coefficient $\sigma$, starts at $x$, and the firm exits when $s$ hits $b$. The measure of
firms grows at rate $\eta$. With $\phi$ the standard normal density, let

$$\psi(a, s \mid x) = \frac{1}{\sigma\sqrt a}\Bigl[\phi\Bigl(\frac{s - x - \mu a}{\sigma\sqrt a}\Bigr) - e^{-\mu(x-b)/(\sigma^2/2)}\phi\Bigl(\frac{s + x - 2b - \mu a}{\sigma\sqrt a}\Bigr)\Bigr],$$

and let $\alpha$ and $-\alpha^*$ be the roots of $-\eta + \mu z + \tfrac12\sigma^2z^2$:

$$\alpha = -\frac{\mu}{\sigma^2} + \sqrt{\Bigl(\frac{\mu}{\sigma^2}\Bigr)^2 + \frac{\eta}{\sigma^2/2}},\qquad \alpha^* = \frac{\mu}{\sigma^2} + \sqrt{\Bigl(\frac{\mu}{\sigma^2}\Bigr)^2 + \frac{\eta}{\sigma^2/2}} .$$

1. *Roots.* $\alpha > 0$ and $\alpha^* > 0$, $\alpha\alpha^* = \eta/(\sigma^2/2)$, and $\alpha > 1$ if and only if $\eta > \mu + \tfrac12\sigma^2$.
2. *Forward equation and boundaries.* For $a > 0$ and $s > b$, $f = e^{-\eta a}\psi(a, s \mid x)$ satisfies

    $$D_af = -\eta f - \mu D_sf + \tfrac12\sigma^2D_{ss}f .$$

    Moreover, $\psi(a, b \mid x) = 0$ for all $a > 0$, and as $a \to 0$, $\psi(a, \cdot \mid x)$ tends to the point mass at $x$ on $(b, \infty)$.

3. *Size density given entry size.* The total mass is

    $$\int_0^\infty\!\int_b^\infty e^{-\eta a}\psi(a, s \mid x)\,ds\,da = \frac{1 - e^{-\alpha^*(x-b)}}{\eta},$$

    and the normalized size density $\pi(s \mid x)$, from integrating over ages, is

    $$\pi(s \mid x) = \frac{\alpha\alpha^*}{(\alpha + \alpha^*)(e^{\alpha^*(x-b)} - 1)}\cdot\begin{cases}e^{\alpha^*(s-b)} - e^{-\alpha(s-b)}, & b \le s \le x,\\ \bigl(e^{\alpha^*(x-b)} - e^{-\alpha(x-b)}\bigr)e^{-\alpha(s-x)}, & s \ge x .\end{cases}$$

    This equals the source's equation (20).

4. *Pareto tail.* Conditional on $s \ge x$, $P(s > x + t \mid s \ge x) = e^{-\alpha t}$, so $e^s$ has a Pareto tail with index $\alpha$. The mean of $e^s$ under $\pi(\cdot \mid x)$ is finite if and only if $\alpha > 1$.

*Proof.*

*Part 1.* The polynomial is $-\eta$ at $0$ and opens upward, so it has one positive and one negative root, namely $\alpha$ and $-\alpha^*$. The product of the roots gives $\alpha\alpha^* = \eta/(\sigma^2/2)$. Since
$-\alpha^* < 0 < 1$, $1 < \alpha$ if and only if the polynomial is negative at $1$, that is $-\eta + \mu + \sigma^2/2 < 0$.

*Part 2.* Each of the two terms of $\psi$ is a constant times a Gaussian density in $s$ with mean $c + \mu a$ and variance $\sigma^2a$, for $c = x$ and $c = 2b - x$. Each such density solves
$D_a = -\mu D_s + \tfrac12\sigma^2D_{ss}$, and the factor $e^{-\eta a}$ adds $-\eta f$. At $s = b$, the two exponents are $-(x - b + \mu a)^2/(2\sigma^2a)$ and $-(x - b - \mu a)^2/(2\sigma^2a)$. These differ by
$-2\mu(x-b)/\sigma^2$, which the factor $e^{-\mu(x-b)/(\sigma^2/2)}$ cancels, so $\psi(a, b \mid x) = 0$. As $a \to 0$, the first term tends to the point mass at $x$. The second tends to $0$ on $s > b$, because its center
$2b - x$ lies below $b$.

*Part 3.* Let $g(s) = \int_0^\infty e^{-\eta a}\psi(a, s \mid x)\,da$, and write $u = s - b$, $X = x - b$. Integrating the forward equation over $a > 0$, and using the limit at $a = 0$, gives
$\tfrac12\sigma^2g'' - \mu g' - \eta g = -\delta_x$, with $g(b) = 0$ and $g \to 0$ at $\infty$. The roots of $\tfrac12\sigma^2z^2 - \mu z - \eta$ are $\alpha^*$ and $-\alpha$. So

$$g = C\bigl(e^{\alpha^*u} - e^{-\alpha u}\bigr)\ \text{for}\ u \le X,\qquad g = C\bigl(e^{\alpha^*X} - e^{-\alpha X}\bigr)e^{-\alpha(u-X)}\ \text{for}\ u \ge X .$$

The jump $g'(x^-) - g'(x^+) = C(\alpha + \alpha^*)e^{\alpha^*X} = 2/\sigma^2$ gives $C = 2e^{-\alpha^*X}/(\sigma^2(\alpha + \alpha^*))$. Integrating $g$ gives

$$\int_b^\infty g = C\Bigl[\frac{e^{\alpha^*X} - 1}{\alpha^*} + \frac{e^{-\alpha X} - 1}{\alpha} + \frac{e^{\alpha^*X} - e^{-\alpha X}}{\alpha}\Bigr] = C\,\frac{(\alpha + \alpha^*)(e^{\alpha^*X} - 1)}{\alpha\alpha^*},$$

which equals $(1 - e^{-\alpha^*X})/\eta$ by part 1. Dividing $g$ by this gives the displayed $\pi$. Expanding the source's $\min$ for $s \le x$ and for $s \ge x$ gives the same two pieces.

*Part 4.* On $s \ge x$, $\pi$ is proportional to $e^{-\alpha(s-x)}$, which gives the tail. $\int_x^\infty e^se^{-\alpha(s-x)}ds$ is finite if and only if $\alpha > 1$, and the part on $[b, x]$ is bounded. $\square$

A numerical check confirms parts 2–3. For two parameter sets, including $(\mu, \sigma, \eta, b, x) = (-0.02, 0.3, 0.03, 0, 0.7)$, direct quadrature of $\eta\int e^{-\eta a}\psi\,da/(1 - e^{-\alpha^*(x-b)})$ matches the
closed form to six digits at every tested $s$. The PDE residual is below $10^{-7}$.

The source states the forward equation (14) with boundary conditions (15)–(16), the solution (its Lemma 1), the roots (its Remark), the normalization and (20). The
proofs here are this page's own; uniqueness of the solution of (14)–(16) is not proved here. The source's equilibrium construction, its Proposition 1 on the balanced
growth path, and Sections V–VI are not stated.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, Section III, Assumption 4, equations (14)–(18) and (20), Lemma 1 and the Remark (printed pp.1116–1120).
