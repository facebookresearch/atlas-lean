# Algebraic immunity of a Boolean function

The algebraic immunity $\mathrm{AI}(f)$ of a Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ is the minimum algebraic degree of a nonzero annihilator $g \in \mathcal{B}_n$ satisfying either $f \cdot g = 0$ or $(1 \oplus f) \cdot g = 0$.

Let $n \ge 1$ and $f \in \mathcal{B}_n$ be a Boolean function on $\mathbb{F}_2^n$. Define the *annihilator ideal* of $f$ as

$$
\mathrm{AN}(f) = \bigl\{ g \in \mathcal{B}_n : f(x) g(x) = 0 \text{ for all } x \in \mathbb{F}_2^n \bigr\}.
$$

1. **Algebraic immunity:** For any nonconstant $f \in \mathcal{B}_n$, the *algebraic immunity* of $f$ is

$$
\mathrm{AI}(f) = \min \bigl\{ \deg(g) : g \in (\mathrm{AN}(f) \cup \mathrm{AN}(1 \oplus f)) \setminus \{0\} \bigr\}.
$$

For constant functions $f \equiv 0$ or $f \equiv 1$, set $\mathrm{AI}(f) = 0$ (since the nonzero constant $g = 1$ annihilates $f$ or $1 \oplus f$).
2. **Equivalence with low-degree multiples (Meier–Pasalic–Carlet, 2004):** For any nonconstant $f \in \mathcal{B}_n$ and integer $d \ge 1$, there exists a nonzero polynomial $g \in \mathcal{B}_n$ of degree at most $d$ such that $\deg(f \cdot g) \le d$ if and only if $\mathrm{AI}(f) \le d$. Indeed, if $h = f g$ has degree $\le d$, then either $h = 0$ (so $g \in \mathrm{AN}(f)$) or $h \neq 0$ and $(1 \oplus f) h = (1 \oplus f) f g = 0$ (so $h \in \mathrm{AN}(1 \oplus f)$).

## Depends on

- [Algebraic normal form and algebraic degree of a Boolean function](algebraic-normal-form-and-degree-of-boolean-functions.md)

## Proof depends on

None.

## Sources

- W. Meier, E. Pasalic, and C. Carlet, "Algebraic Attacks and Decomposition of Boolean Functions", *EUROCRYPT 2004*, LNCS 3027, Springer, 2004, Sections 3 and 4 ([DOI 10.1007/978-3-540-24676-3_28](https://doi.org/10.1007/978-3-540-24676-3_28)).
- C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press, 2021, Section 3.1.5 ([DOI 10.1017/9781108606806](https://doi.org/10.1017/9781108606806)).
