# Newton–Kantorovich theorem in Banach spaces

For a $C^1$ map $f : \Omega \subset X \to Y$ between Banach spaces, whenever the initial Newton step $\lambda$, inverse-derivative norm $\mu$, and Lipschitz constant $\nu$ satisfy $0 < \lambda \mu \nu \le 1/2$, Newton's iteration converges inside an explicit ball to a locally unique zero of $f$.

**Theorem (Ciarlet–Mardare, Theorem 3).** Let $X$ and $Y$ be Banach spaces, let $\Omega \subset X$ be open, let $x_0 \in \Omega$, and let $f \in C^1(\Omega; Y)$ be such that $f'(x_0) \in \mathcal{L}(X; Y)$ is bijective (so $f'(x_0)^{-1} \in \mathcal{L}(Y; X)$). Assume there exist constants $\lambda, \mu, \nu > 0$ satisfying $0 < \lambda \mu \nu \le \frac{1}{2}$ and $B(x_0; r) \subset \Omega$ where $r := \frac{1}{\mu\nu}$, such that:

1. $\|f'(x_0)^{-1} f(x_0)\|_X \le \lambda$;
2. $\|f'(x_0)^{-1}\|_{\mathcal{L}(Y; X)} \le \mu$;
3. $\|f'(x) - f'(\tilde{x})\|_{\mathcal{L}(X; Y)} \le \nu \|x - \tilde{x}\|_X$ for all $x, \tilde{x} \in B(x_0; r)$.

Then $f'(x) \in \mathcal{L}(X; Y)$ is bijective at every $x \in B(x_0; r)$, and the Newton iterates $x_{k+1} := x_k - f'(x_k)^{-1} f(x_k)$ ($k \ge 0$) remain in $\overline{B(x_0; r_-)}$ where $r_- := \frac{1 - \sqrt{1 - 2\lambda\mu\nu}}{\mu\nu} \le r$ and converge to a zero $a \in \overline{B(x_0; r_-)}$ of $f$ satisfying, for every $k \ge 0$,

$$
\|x_k - a\|_X \le \frac{r}{2^k}\left(\frac{r_-}{r}\right)^{2^k} \quad \text{if } \lambda\mu\nu < \frac{1}{2}, \qquad \|x_k - a\|_X \le \frac{r}{2^k} \quad \text{if } \lambda\mu\nu = \frac{1}{2}.
$$

Moreover, setting $r_+ := \frac{1 + \sqrt{1 - 2\lambda\mu\nu}}{\mu\nu}$: if $\lambda\mu\nu < \frac{1}{2}$, $B(x_0; r_+) \subset \Omega$, and $f'$ is $\nu$-Lipschitz on $B(x_0; r_+)$, then $a$ is the unique zero of $f$ in $B(x_0; r_+)$; if $\lambda\mu\nu = \frac{1}{2}$ and $\overline{B(x_0; r)} \subset \Omega$, then $a$ is the unique zero of $f$ in $\overline{B(x_0; r)}$.

## Depends on

None.

## Proof depends on

- [Local quadratic convergence of Newton's method](../../numerical-analysis/newton-s-method/newton-method-local-quadratic-convergenc.md)
- [Local convergence of fixed-point iteration](../../numerical-analysis/fixed-point-iteration/local-convergence-of-fixed-point-iteration.md)

## Sources

- P. G. Ciarlet and C. Mardare, *On the Newton–Kantorovich theorem*, Anal. Appl. 10(3) (2012), 249–269, Section 3, Theorem 3, [DOI:10.1142/s0219530512500121](https://doi.org/10.1142/s0219530512500121).
