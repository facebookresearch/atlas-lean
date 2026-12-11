# Gerber–Shiu penalty function of a spectrally negative Lévy process

Let $X$ be a [spectrally negative Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md) with Lévy–Khintchin triple $(\gamma, \sigma, \nu)$ and $\int_{(-\infty, -1]} |x|\, \nu(dx) < \infty$, let $\bar\nu$ be the image of $\nu$ under $x \mapsto -x$, a measure on $(0, \infty)$, and let $q > 0$, with right inverse $\Phi$ of the Laplace exponent and [scale functions](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) $W^{(q)}$ and $Z^{(q)}$. Let $w : (-\infty, 0] \to \mathbb R$ be right-continuous with left limits, left-continuous at $0$ with a finite left derivative $w'_-(0)$ there, and such that

$$\sup_{y > 1} \int_{[y, \infty)} \sup_{u \in [y - 1, y]} |w(u - z)|\, \bar\nu(dz) < \infty.$$

For $x > 0$ put $w_\nu(x) = \int_{(x, \infty)} (w(x - z) - w(0))\, \bar\nu(dz)$, and let $F_w(x) = w(x)$ for $x < 0$ and

$$F_w(x) = \frac{\sigma^2}{2}\, w'_-(0)\, W^{(q)}(x) + w(0)\, Z^{(q)}(x) - \int_0^x W^{(q)}(x - y)\, w_\nu(y)\, dy, \qquad x \ge 0.$$

Then, with $\tau_0^- = \inf\{t \ge 0 : X_t < 0\}$, for every $x \in \mathbb R$

$$E_x\bigl[e^{-q\tau_0^-}\, w(X_{\tau_0^-})\, \mathbf 1_{\{\tau_0^- < \infty\}}\bigr] = F_w(x) - W^{(q)}(x)\, \kappa_w,$$

where

$$\kappa_w = \frac{\sigma^2}{2}\, w'_-(0) + \frac{q}{\Phi(q)}\, w(0) - \int_0^\infty e^{-\Phi(q) x}\, w_\nu(x)\, dx.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md): $X$, its triple and $\Phi$; $P_x$ as on the [Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/levy-process.md) page.
- [Scale functions of a spectrally negative Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W^{(q)}$ and $Z^{(q)}$.

## Proof depends on

No proof is written here yet.

## Sources

- F. Avram, Z. Palmowski and M. R. Pistorius, "On Gerber–Shiu functions and optimal dividend distribution for a Lévy risk process in the presence of a penalty function", *Annals of Applied Probability* 25(4):1868–1935, 2015, <https://doi.org/10.1214/14-AAP1038>, Section 1, (1.3)–(1.4) (integrable spectrally negative Lévy process, jump measure $\nu$ on $(0, \infty)$), Definition 2.1(i) (the class $\mathcal R_0$ of pay-offs), Section 5, Proposition 5.4 with the representation of $F_w$ in Lemma 5.6, equation (5.13).
