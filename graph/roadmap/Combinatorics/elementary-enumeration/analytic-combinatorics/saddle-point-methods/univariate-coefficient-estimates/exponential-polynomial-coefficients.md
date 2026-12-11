# Coefficients of an exponential of a nonnegative polynomial

Let $P(z)=\sum_{j=1}^{m}p_jz^j$ with $p_j\ge 0$ and $\gcd\{j:p_j\ne0\}=1$. For each $n\ge1$ let $r_n>0$ solve $r_nP'(r_n)=n$, and put $\lambda_n=(r\,d/dr)^2P(r)|_{r=r_n}$. Then

$$[z^n]e^{P(z)}\sim\frac{e^{P(r_n)}}{r_n^n\sqrt{2\pi\lambda_n}}\qquad(n\to\infty).$$

## Proof depends on

- [Admissibility of a polynomial exponential with eventually positive coefficients](eventual-positivity-and-admissibility.md)
- [Coefficient asymptotic for an admissible entire function](entire-hayman-coefficient-estimate.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.1, Corollary VIII.2, pp. 568–569, with Theorem VIII.5(iii), p. 568](https://ac.cs.princeton.edu/home/AC.pdf).

## Expansion

Missing prerequisite: eventual strict positivity of the coefficients of $e^{P}$ for the gcd-one support in Corollary VIII.2 (pp. 568–569).
