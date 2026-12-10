# Wirtinger flow regularity condition and deterministic linear convergence

The regularity condition $\mathrm{RC}(\alpha, \beta, \varepsilon)$ extends strong convexity and smoothness to the phase-quotient geometry around $x_0$: whenever it holds on a local basin $E(\varepsilon)$, every Wirtinger flow iterate started in $E(\varepsilon)$ with step size $\mu \le 2/\beta$ stays in $E(\varepsilon)$ and converges geometrically to $x_0$ up to phase.

Let $x_0 \in \mathbb{C}^n \setminus \{0\}$, let $\varepsilon > 0$, and define the phase-aligned local neighborhood

$$
E(\varepsilon) = \bigl\{ z \in \mathbb{C}^n : d_{\sim}(z, x_0) \le \varepsilon\,\|x_0\|_2 \bigr\}.
$$

For each $z \in \mathbb{C}^n$, let $\phi(z) \in [0, 2\pi)$ achieve the quotient distance $\|z - e^{i\phi(z)} x_0\|_2 = d_\sim(z, x_0)$ (explicitly, $e^{i\phi(z)} = \langle z, x_0 \rangle / |\langle z, x_0 \rangle|$ whenever $\langle z, x_0 \rangle \ne 0$). The objective $f$ satisfies the **regularity condition** $\mathrm{RC}(\alpha, \beta, \varepsilon)$ with constants $\alpha, \beta > 0$ (which necessarily satisfy $\alpha \beta \ge 4$ by Cauchy–Schwarz) if for every $z \in E(\varepsilon)$,

$$
\operatorname{Re}\bigl\langle \nabla f(z),\, z - e^{i\phi(z)} x_0 \bigr\rangle \ge \frac{1}{\alpha}\,d_{\sim}(z, x_0)^2 + \frac{1}{\beta}\,\|\nabla f(z)\|_2^2.
$$

**Deterministic linear convergence.** Assume $f$ satisfies $\mathrm{RC}(\alpha, \beta, \varepsilon)$, let $z_0 \in E(\varepsilon)$, and run $z_{k+1} = z_k - \mu \nabla f(z_k)$ with any constant step size $0 < \mu \le 2 / \beta$. Then every iterate stays in $E(\varepsilon)$ and satisfies

$$
d_{\sim}(z_k, x_0)^2 \le \left(1 - \frac{2\mu}{\alpha}\right)^k d_{\sim}(z_0, x_0)^2 \qquad \text{for all } k \ge 0,
$$

because expanding $\|z_{k+1} - e^{i\phi(z_k)} x_0\|_2^2 = \|z_k - e^{i\phi(z_k)} x_0\|_2^2 - 2\mu \operatorname{Re}\langle \nabla f(z_k), z_k - e^{i\phi(z_k)} x_0 \rangle + \mu^2 \|\nabla f(z_k)\|_2^2$ cancels the gradient-norm term whenever $\mu \le 2 / \beta$.

## Depends on

- [Wirtinger flow objective and complex gradient](wirtinger-flow-objective-and-gradient.md)
- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on

- [Wirtinger flow objective and complex gradient](wirtinger-flow-objective-and-gradient.md)
- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)
- [Cauchy–Schwarz inequality](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- E. J. Candès, X. Li, and M. Soltanolkotabi, *Phase retrieval via Wirtinger flow: Theory and algorithms*, IEEE Trans. Inform. Theory 61 (2015), 1985–2007, Definition 7.9 and Lemma 7.10, [doi:10.1109/TIT.2015.2399924](https://doi.org/10.1109/TIT.2015.2399924).
