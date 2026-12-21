# Coefficient expansion in inverse powers of the logarithm

Fix $a,b\in\mathbb C$ and let $G(s)=1/\Gamma(s)$ denote the entire reciprocal gamma function. This includes its zero values at the nonpositive integers. For every integer $J\ge0$, the ordinary coefficients of the normalised model $M_{a,b}$ satisfy

$$
[w^n]M_{a,b}(w)=n^{a-1}(\log n)^b\left(
\sum_{j=0}^J \binom{b}{j}\,G^{(j)}(a)(\log n)^{-j}
+O((\log n)^{-J-1})\right).
$$

The binomial factor is the falling product of $j$ factors starting at $b$, divided by $j!$, and is $1$ for $j=0$. The powers of $n$ and of $\log n$ use their positive real bases for $n>1$. For $a\notin\{0,-1,-2,\ldots\}$, the term with $j=0$ gives the leading equivalent. At $a=-m$ with $m\in\mathbb Z_{\ge0}$, it vanishes; when $b\ne0$ the first nonzero term uses $bG'(-m)$ and has one less power of $\log n$. For $b=0$ at those exponents the model is a polynomial. If $b$ is a nonnegative integer, the inverse-logarithm sum has no terms with $j>b$; that termination does not assert an exact coefficient identity.

## Depends on

- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Inverse-logarithm coefficient expansion with Hankel moments](inverse-log-hankel-moment-expansion.md), for the same expansion with logarithmic Hankel moments as coefficients.
- [Logarithmic moments of the Hankel integral for the reciprocal gamma function](hankel-log-moments.md), for the values of those moments through the derivatives of $G$.
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md), for the simple zeros of $G$ at the nonpositive integers.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Theorem VI.2 and Eq. (21), p. 385](https://ac.cs.princeton.edu/home/AC.pdf); [Figure VI.4 and Eq. (24), pp. 386–387](https://ac.cs.princeton.edu/home/AC.pdf); [§B.3, simple gamma poles, p. 744](https://ac.cs.princeton.edu/home/AC.pdf) and [entire reciprocal gamma, Eq. (15), p. 746](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Andrew Odlyzko, [*Singularity Analysis of Generating Functions*](https://doi.org/10.1137/0403019), SIAM J. Discrete Math. 3 (1990), 216–240, Theorem 3A, p. 227, with their $\alpha=-a$ and $\gamma=b$; the remarks on particular cases after Corollary 6, pp. 231–232.
