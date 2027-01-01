# Spectral inclusion for a polynomial times an inverse linear factor in a Banach algebra

Let $\mathcal B$ be a complex Banach algebra with identity $1$, for example the bounded operators on a nonzero complex Banach space. Let $x\in\mathcal B$ have spectrum $\sigma(x)$, let $a\in\mathbb C\setminus\sigma(x)$, and let $q$ be a complex polynomial. Put $s=(a1-x)^{-1}q(x)$. Then

$$
\sigma(s)\subseteq\Bigl\{\frac{q(\lambda)}{a-\lambda}:\lambda\in\sigma(x)\Bigr\} .
$$

Here $q(x)$ is the polynomial evaluated at $x$, with $x^0=1$. The case $q=1$ is the inclusion $\sigma((a1-x)^{-1})\subseteq\{1/(a-\lambda):\lambda\in\sigma(x)\}$.

## Depends on

- The spectrum $\sigma(y)$ of an element $y$: the complex $\lambda$ for which $y-\lambda1$ is not invertible in $\mathcal B$.

## Proof depends on

- [Spectral radius formula in a complex Banach algebra](spectral-radius-formula.md): in a nonzero complex Banach algebra the spectrum of every element is nonempty, used when $r=0$.
- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md): §2, item 4: $\mathbb C$ is algebraically closed (the fundamental theorem of algebra).
- [Polynomials splitting into linear factors](../../../Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/README.md): a polynomial over an algebraically closed field splits, so a nonzero complex polynomial is a nonzero constant times $\prod(X-\lambda_i)$, the empty product for a constant.
- Products of commuting invertible elements are invertible, and evaluation $p\mapsto p(x)$ is additive and multiplicative.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
