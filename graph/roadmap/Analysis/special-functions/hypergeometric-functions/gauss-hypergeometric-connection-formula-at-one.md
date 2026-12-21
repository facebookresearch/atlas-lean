# Connection formula of the Gauss hypergeometric function at 1

When $c - a - b$ is not an integer, the Gauss hypergeometric function near $z = 1$ is a combination of two hypergeometric functions of $1 - z$, one of them multiplied by $(1 - z)^{c-a-b}$.

Let $a, b, c \in \mathbb{C}$ with $c \notin \{0, -1, -2, \dots\}$ and $c - a - b \notin \mathbb{Z}$. Let $F$ denote the principal branch of the Gauss hypergeometric function, the [continuation of the Gauss series to the slit plane](gauss-hypergeometric-continuation-to-the-slit-plane.md) $\mathbb{C} \setminus [1, \infty)$, let $\Gamma$ be the [gamma function](../gamma-function/gamma-function-no-zeros.md), and let $(1 - z)^{s} = \exp(s \log(1 - z))$ with the principal logarithm.

**Theorem.** For every $z \in \mathbb{C}$ with $z \notin (-\infty, 0]$ and $z \notin [1, \infty)$,

$$
\begin{aligned}
F(a, b; c; z) ={}& \frac{\Gamma(c)\, \Gamma(c - a - b)}{\Gamma(c - a)\, \Gamma(c - b)}\, F(a, b; a + b - c + 1; 1 - z) \\
&+ (1 - z)^{c - a - b}\, \frac{\Gamma(c)\, \Gamma(a + b - c)}{\Gamma(a)\, \Gamma(b)}\, F(c - a, c - b; c - a - b + 1; 1 - z),
\end{aligned}
$$

where a factor $1/\Gamma(x)$ is read as $0$ when $x$ is a nonpositive integer.

The condition $c - a - b \notin \mathbb{Z}$ keeps $\Gamma(c - a - b)$, $\Gamma(a + b - c)$ and the two lower parameters away from poles. The second source writes the formula with the condition $|\arg(1 - z)| < \pi$, and notes that each term has a pole when $c = a + b \pm m$ for $m = 0, 1, 2, \dots$. The first source states it in terms of the regularized function $F(a, b; c; z)/\Gamma(c)$, in which the gamma factors appear as reciprocals, for $|\operatorname{ph} z| < \pi$ and $|\operatorname{ph}(1 - z)| < \pi$. For $c = 1$ the formula is (60) of Flajolet and Sedgewick, *Analytic Combinatorics*, p. 423.

## Depends on

- [Continuation of the Gauss hypergeometric function to the slit plane](gauss-hypergeometric-continuation-to-the-slit-plane.md)
- [The complex gamma function has no zeros away from its poles](../gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- The proof the first source refers to for (15.8.4): F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997 (a reprint, with corrections, of the Academic Press edition of 1974), Chapter 5, §10 (not yet a page here)

## Sources

- NIST Digital Library of Mathematical Functions, Release 1.2.8 of 2026-09-15, §15.8(i), (15.8.4), <https://dlmf.nist.gov/15.8>.
- M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions*, National Bureau of Standards Applied Mathematics Series 55, 1964, 15.3.6, p. 559.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, §VI.10.2, (60), p. 423.
