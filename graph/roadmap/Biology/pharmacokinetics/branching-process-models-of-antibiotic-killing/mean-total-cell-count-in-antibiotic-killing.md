# Mean total cell count in the antibiotic-killing branching model

In the two-type Galton–Watson model of antibiotic killing, the expected total number of live and dead cells after $n$ generations has a closed form in terms of $m$ and $p_0$, satisfies sharp bounds at fixed offspring mean $m$, and defines a strictly increasing invertible map of $m$ when $p_1 = 0$ and $n \ge 1$.

**Setting.** Work in the [two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md) with probabilities $p_0, p_1, p_2 \ge 0$ summing to $1$ and offspring mean $m = p_1 + 2 p_2 \in [0, 2]$. Use the convention $0^0 = 1$ in power sums. For integer $n \ge 0$, write $\mu_n = \mathbb{E} Z_{n, 1}$.

**Lemma.**

1. *Exact expectations.* For every $n \ge 0$ and every integer $x_0 \ge 1$, $\mathbb{E} X_{n, 1} = m^n$, $\mathbb{E} Y_{n, 1} = p_0 \sum_{k=0}^{n-1} m^k$ (the empty sum is $0$ at $n = 0$), $\mathbb{E} Z_{n, x_0} = x_0 \mu_n$, and

    $$
    \mu_n = m^n + p_0 \sum_{k=0}^{n-1} m^k = \begin{cases} \dfrac{p_2 m^n - p_0}{m - 1}, & m \neq 1, \\[8pt] 1 + p_0 n, & m = 1. \end{cases}
    $$

2. *Sharp bounds at fixed offspring mean.* For every $n \ge 0$:

    - if $m > 1$, then $m^n \le \mu_n \le 1 + \frac{m(m^n - 1)}{2(m - 1)}$;
    - if $m = 1$, then $1 \le \mu_n \le 1 + \frac{n}{2}$;
    - if $m < 1$, then $1 \le \mu_n \le 1 + \frac{m(1 - m^n)}{2(1 - m)}$.

    For each $m \in [0, 2]$, the upper bound is attained at $(p_0, p_1, p_2) = (1 - m/2, 0, m/2)$; the lower bound is attained at $(0, 2 - m, m - 1)$ when $m \ge 1$ and at $(1 - m, m, 0)$ when $m \le 1$.

3. *Monotonicity and inverse when $p_1 = 0$.* Under the restriction $p_1 = 0$ (so $p_2 = m/2$ and $p_0 = 1 - m/2$), $\mu_n$ depends on $m$ alone via

    $$
    \mu_n(m) = 1 + \frac{1}{2} \sum_{k=1}^n m^k = \begin{cases} 1 + \dfrac{m(m^n - 1)}{2(m - 1)}, & m \neq 1, \\[8pt] 1 + \dfrac{n}{2}, & m = 1. \end{cases}
    $$

    For every $n \ge 1$, the map $\mu_n : [0, 2] \to [1, 2^n]$ is strictly increasing, convex, and smooth with derivative $\mu_n'(m) = \frac{1}{2}\sum_{k=1}^n k m^{k-1} \ge \frac{1}{2} > 0$. Its inverse $\psi_n : [1, 2^n] \to [0, 2]$ is continuous and strictly increasing on $[1, 2^n]$, and continuously differentiable on $(1, 2^n)$ with $\psi_n'(\mu_n(m)) = 1/\mu_n'(m)$ for all $m \in (0, 2)$.

## Depends on

- [Two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md)

## Proof depends on

- [Two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md)

## Proof sketch

Conditioning on $\mathbf{X}_n$ gives

$$
\mathbb{E}[\mathbf{X}_{n+1} \mid \mathbf{X}_n] = \mathbf{X}_n \mathbf{M},
$$

so $\mathbb{E}\mathbf{X}_{n, 1} = (1, 0)\mathbf{M}^n$ by induction on $n$. Since $p_0 + p_1 + p_2 = 1$ and $m = p_1 + 2 p_2$, substituting $m - 1 + p_0 = p_2$ rewrites $m^n(1 + p_0/(m-1)) - p_0/(m-1)$ as $(p_2 m^n - p_0)/(m - 1)$ for $m \neq 1$. At fixed $m$, the feasible range of $p_0$ is $[\max(0, 1 - m),\, 1 - m/2]$, and $\mu_n$ is affine and nondecreasing in $p_0$, giving the stated sharp bounds. When $p_1 = 0$, $\mu_n(m)$ is a polynomial with positive coefficients for $1 \le k \le n$, which establishes strict monotonicity, convexity, and the positive derivative bound for $n \ge 1$.

## Sources

- Anita Bogdanov, Péter Kevei, Máté Szalai and Dezső Virok, "Stochastic Modeling of In Vitro Bactericidal Potency", *Bulletin of Mathematical Biology* 84(1) (2022), 6, <https://doi.org/10.1007/s11538-021-00967-4>; section, lemma, and equation locators verified in the authors' manuscript arXiv:2104.11525v1 (2021), Section 2 (Lemma 1 and Eqs. (4)–(6)), Section 3, and Appendix (Proof of Lemma 1), <https://doi.org/10.48550/arXiv.2104.11525>.
