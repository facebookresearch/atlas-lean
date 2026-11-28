# Fuchs's theorem on the minimum modulus of Fabry gap series

This settles [Erdős Problem 516 on the minimum modulus of Fabry gap series](fabry-gap-min-modulus-limsup.md) in the affirmative: its statement holds.

Fuchs proved (Theorem 1) that if $f(z) = \sum_k a_k z^{n_k}$, with every $a_k \ne 0$ (so the $n_k$ are exactly the exponents of the nonzero Taylor coefficients), is entire of finite order and its increasing exponents satisfy $n_k / k \to \infty$, then for every $\varepsilon > 0$ the inequality $\log m(r) > (1 - \varepsilon) \log M(r)$ holds outside a set of $r$ of logarithmic density $0$, where $m(r)$ and $M(r)$ are the minimum and maximum of $|f|$ on $|z| = r$. Such a set cannot contain all large $r$, so for every $0 < \varepsilon < 1$ there are arbitrarily large $r$ with $M(r)^{1 - \varepsilon} \le m(r)$, which is the unfolded form of the linked statement.

## Sources

- T. F. Bloom, Erdős Problems, Problem #516, https://www.erdosproblems.com/516 (status PROVED (LEAN)); resolution: W. H. J. Fuchs, Proof of a conjecture of G. Pólya concerning gap series, Illinois J. Math. 7 (1963), 661-667, Theorem 1: if f = ∑ c_n z^\{λ_n\} with nonzero c_n is entire of finite order and the increasing exponents satisfy λ_n / n → ∞, then for every ε > 0, log L(r, f) > (1 - ε) log M(r, f) outside a set of r of logarithmic density 0 (L the minimum modulus); erdosproblems.com/516, https://doi.org/10.1215/ijm/1255645102.
