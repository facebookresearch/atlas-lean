# Irrationality measure from exponential integer linear forms

Let $\alpha \in \mathbb{R}$, and suppose $(p_n)_{n \ge 1}$ and $(q_n)_{n \ge 1}$ are sequences of integers with $q_n \alpha - p_n \ne 0$ for all sufficiently large $n$. If there exist positive real numbers $\sigma > 0$ and $\tau > 0$ such that

$$
\limsup_{n \to \infty} \frac{\log |q_n|}{n} \le \sigma
\qquad\text{and}\qquad
\lim_{n \to \infty} \frac{\log |q_n \alpha - p_n|}{n} = -\tau,
$$

then $\alpha$ is irrational and its irrationality exponent $\mu(\alpha)$ satisfies

$$
\mu(\alpha) \le 1 + \frac{\sigma}{\tau}.
$$

Here $\log$ denotes the natural logarithm, and for $q_n = 0$ the convention $\log 0 = -\infty$ is understood in the upper limit.

## Depends on

- [Irrationality Exponent](../../../not-yet-classified/irrationality-exponent/irrationality-exponent.md)

## Proof depends on

- [Irrationality Exponent](../../../not-yet-classified/irrationality-exponent/irrationality-exponent.md)
- [Irrationality Exponent le of finite](../../../not-yet-classified/irrationality-exponent/irrationality-exponent-le-of-finite.md)
- [Irrational Of Int Linear Forms](../../../not-yet-classified/irrational-of-tendsto-int-linear-forms.md)

## Proof route

Irrationality follows immediately from $0 < |q_n \alpha - p_n| \to 0$. For any $\varepsilon \in (0, \tau / 2)$, pick $N_0$ so that $|q_n| \le e^{(\sigma + \varepsilon)n}$ and $e^{-(\tau + \varepsilon)n} \le |q_n \alpha - p_n| \le e^{-(\tau - \varepsilon)n}$ for all $n \ge N_0$. Given integers $p, q$ with $q$ sufficiently large, choose $n = \lceil \log(2q) / (\tau - \varepsilon) \rceil \ge N_0$, so $q |q_n \alpha - p_n| < 1/2$. If $q_n p \ne p_n q$, then $1 \le |q_n p - p_n q| \le |q_n| |q\alpha - p| + q |q_n \alpha - p_n| < q |q_n| |\alpha - p/q| + 1/2$, giving $|\alpha - p/q| > (2 q |q_n|)^{-1} \gg q^{-1 - (\sigma + \varepsilon)/(\tau - \varepsilon)}$. If instead $q_n p = p_n q$, then $q_n \ne 0$ (since $q_n \alpha - p_n \ne 0$) and $|\alpha - p/q| = |q_n \alpha - p_n| / |q_n| \ge e^{-(\sigma + \tau + 2\varepsilon)n} \gg q^{-1 - (\sigma + 3\varepsilon)/(\tau - \varepsilon)}$. Letting $\varepsilon \to 0^+$ yields $\mu(\alpha) \le 1 + \sigma / \tau$.

## Sources

- M. Hata, [*Rational approximations to $\pi$ and some other numbers*](https://doi.org/10.4064/aa-63-4-335-349), *Acta Arithmetica* 63 (1993), no. 4, pp. 335–349, Lemma 2.1.
- G. Rhin and C. Viola, [*On a permutation group related to $\zeta(2)$*](https://doi.org/10.4064/aa-77-1-23-56), *Acta Arithmetica* 77 (1996), no. 1, pp. 23–56, Lemma 2.1.
- J. M. Borwein and P. B. Borwein, *Pi and the AGM: A Study in Analytic Number Theory and Computational Complexity*, Wiley-Interscience, 1987, §11.3, Lemma 11.1.
