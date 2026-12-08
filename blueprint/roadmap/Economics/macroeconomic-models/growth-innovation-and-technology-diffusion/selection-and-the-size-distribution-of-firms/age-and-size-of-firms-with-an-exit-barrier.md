# Age and size of firms with an exit barrier

Let $\mu \in \mathbb{R}$, $\sigma > 0$, $\eta > 0$ and $b < x$. Log size $s$ of a firm follows a Brownian motion with drift $\mu$ and diffusion coefficient $\sigma$, starts at $x$, and the firm exits when $s$ hits $b$. The measure of
firms grows at rate $\eta$. With $\phi$ the standard normal density, let

$$\psi(a, s \mid x) = \frac{1}{\sigma\sqrt a}\Bigl[\phi\Bigl(\frac{s - x - \mu a}{\sigma\sqrt a}\Bigr) - e^{-\mu(x-b)/(\sigma^2/2)}\phi\Bigl(\frac{s + x - 2b - \mu a}{\sigma\sqrt a}\Bigr)\Bigr],$$

and let $\alpha$ and $-\alpha^*$ be the roots of $-\eta + \mu z + \tfrac12\sigma^2z^2$:

$$\alpha = -\frac{\mu}{\sigma^2} + \sqrt{\Bigl(\frac{\mu}{\sigma^2}\Bigr)^2 + \frac{\eta}{\sigma^2/2}},\qquad \alpha^* = \frac{\mu}{\sigma^2} + \sqrt{\Bigl(\frac{\mu}{\sigma^2}\Bigr)^2 + \frac{\eta}{\sigma^2/2}} .$$

1. *Roots.* $\alpha > 0$ and $\alpha^* > 0$, and $\alpha > 1$ if and only if $\eta > \mu + \tfrac12\sigma^2$.
2. *Forward equation and boundaries.* For $a > 0$ and $s > b$, $f = e^{-\eta a}\psi(a, s \mid x)$ satisfies

    $$D_af = -\eta f - \mu D_sf + \tfrac12\sigma^2D_{ss}f .$$

    Moreover, $\psi(a, b \mid x) = 0$ for all $a > 0$, and as $a \to 0$, $\psi(a, \cdot \mid x)$ tends to the point mass at $x$ on $(b, \infty)$.

3. *Size density given entry size.* The total mass is

    $$\int_0^\infty\!\int_b^\infty e^{-\eta a}\psi(a, s \mid x)\,ds\,da = \frac{1 - e^{-\alpha^*(x-b)}}{\eta},$$

    and the normalized size density $\pi(s \mid x)$, from integrating over ages, is

    $$\pi(s \mid x) = \frac{\alpha\alpha^*}{(\alpha + \alpha^*)(e^{\alpha^*(x-b)} - 1)}\cdot\begin{cases}e^{\alpha^*(s-b)} - e^{-\alpha(s-b)}, & b \le s \le x,\\ \bigl(e^{\alpha^*(x-b)} - e^{-\alpha(x-b)}\bigr)e^{-\alpha(s-x)}, & s \ge x .\end{cases}$$

    This equals the source's equation (20).

4. *Pareto tail.* Conditional on $s \ge x$, $P(s > x + t \mid s \ge x) = e^{-\alpha t}$, so $e^s$ has a Pareto tail with index $\alpha$. The mean of $e^s$ under $\pi(\cdot \mid x)$ is finite if and only if $\alpha > 1$.

The source states the forward equation (14) with boundary conditions (15)–(16), the solution (its Lemma 1), the roots (its Remark), the normalization and (20). The source's equilibrium construction, its Proposition 1 on the balanced growth path, and Sections V–VI are not stated.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, Section III, Assumption 4, equations (14)–(18) and (20), Lemma 1 and the Remark (printed pp.1116–1120).
