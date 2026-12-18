# A difference-radical degree bound for a polynomial sum

Fix $\kappa\in\mathbb C\setminus\{0\}$. For a nonzero polynomial $f\in\mathbb C[z]$, let $m_w(f)$ be the multiplicity of $w$ as a root, or zero if $f(w)\ne 0$. Its **$\kappa$-difference radical** has a factor $(z-w)$ for each unit of multiplicity at $w$ that is not matched at $w+\kappa$: the exponent of this factor is $\max\{0,m_w(f)-m_{w+\kappa}(f)\}$. Write $d_\kappa(f)$ for the degree of this radical, that is,

$$d_\kappa(f)=\sum_{w\in\mathbb C}\max\{0,m_w(f)-m_{w+\kappa}(f)\}.$$

Let $a,b,c\in\mathbb C[z]$ be pairwise coprime, not all constant, with $a+b=c$. Ishizaki, Korhonen, Li and Tohge prove that

$$\max\{\deg a,\deg b,\deg c\}\le d_\kappa(a)+d_\kappa(b)+d_\kappa(c)-1.$$

The three counts on the right are taken separately, with the same shift for all three polynomials.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the polynomial ring, here with complex coefficients. Pairwise coprime means that no two of $a,b,c$ have a common nonconstant factor.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../zeros-of-polynomials/card-roots-le-degree.md) ensures the sum defining $d_\kappa(f)$ has finite support. The multiplicity $m_w(f)$ is the largest exponent $j$ such that $(z-w)^j$ divides $f$.

## Proof depends on


- For $\Delta_\kappa f(z)=f(z+\kappa)-f(z)$, Lemma 2.1 gives $d_\kappa(f)=\deg f-\deg\gcd(f,\Delta_\kappa f)$.
- After arranging the relation so that $c$ has maximal degree, $a+b=c$ makes each of $\gcd(f,\Delta_\kappa f)$ for $f=a,b,c$ divide $W=a\Delta_\kappa b-b\Delta_\kappa a$, and pairwise coprimality makes their product divide $W$.
- If $W$ vanished, coprimality would force $a\mid\Delta_\kappa a$ and $b\mid\Delta_\kappa b$, impossible unless both were constant since the forward difference with nonzero step lowers the degree of every nonconstant complex polynomial by one; hence $W\ne0$ and $\deg W\le\deg a+\deg b-1$.
- [Root multiplicity under polynomial translation](shifted-root-multiplicity.md)
- [A product of forward-difference gcds divides the difference determinant](difference-gcd-product-divides.md)
- [The difference determinant of a nonconstant coprime pair is nonzero](difference-determinant-nonzero.md)
- [Degree bound for a nonzero difference determinant](difference-determinant-degree-bound.md)

## Sources

- Katsuya Ishizaki, Risto Korhonen, Nan Li and Kazuya Tohge, [*A Stothers–Mason theorem with a difference radical*](https://doi.org/10.1007/s00209-020-02604-7), *Mathematische Zeitschrift* **298** (2021), no. 1–2, 671–696; Zbl 1473.30019. Locators for [arXiv:1806.00209v1](https://arxiv.org/abs/1806.00209v1), titled *Mason’s theorem with a difference radical*: §2, difference radical and (2.1), p. 2; Lemma 2.1, pp. 2–3; Theorem 3.1 and proof, p. 4.
