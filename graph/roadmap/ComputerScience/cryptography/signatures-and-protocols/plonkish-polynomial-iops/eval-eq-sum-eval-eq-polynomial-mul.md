# Multilinear extensions through the equality polynomial

Let $R$ be an integral domain and
$\sigma$ a finite type, and read the Boolean values true and false as $1$ and $0$ in $R$. Let
$f : \{0, 1\}^\sigma \to R$, and let $\tilde f$ be a polynomial in the variables $x_i$,
$i \in \sigma$, with coefficients in $R$, of degree at most one in each variable, with
$\tilde f(b) = f(b)$ for every $b \in \{0, 1\}^\sigma$ (there is exactly one such polynomial, the
multilinear extension of $f$). Then for every $r \in R^\sigma$,

$$\tilde f(r) = \sum_{b \in \{0, 1\}^\sigma} \widetilde{\mathrm{eq}}(r, b)\, f(b).$$

## Sources

- J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage (the version read): Lemma 3.6, p. 29, which states, for a finite field $\mathbb{F}$ and every function $f : \{0, 1\}^v \to \mathbb{F}$, that $\tilde f(x) = \sum_{w \in \{0, 1\}^v} f(w)\, \chi_w(x)$ with $\chi_w(x) = \prod_{i=1}^{v} \bigl(x_i w_i + (1 - x_i)(1 - w_i)\bigr)$ is a multilinear polynomial extending $f$, the multilinear extension of Fact 3.5.
