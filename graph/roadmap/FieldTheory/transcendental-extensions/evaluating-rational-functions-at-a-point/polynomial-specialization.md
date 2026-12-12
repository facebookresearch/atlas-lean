# Evaluation of elements mapped through a polynomial ring

Let $K$ and $L$ be fields, $\varphi:K\to L$ a unital field homomorphism and $a\in L$. For $P\in K[X]$ write $P_\varphi(a)$ for substitution of $a$ after applying $\varphi$ to every coefficient. Let $S$ be a commutative semiring and give $K[X]$ an $S$-algebra structure, with structure map $\rho:S\to K[X]$. For every $u\in S$, let $r$ be the image of $u$ under $S\xrightarrow{\rho}K[X]\hookrightarrow K(X)$. Total rational-function evaluation satisfies

$$E_{\varphi,a}(r)=\rho(u)_\varphi(a).$$

Thus the polynomial used on the right is the image of $u$ under the specified structure map, not necessarily an element that was originally given as a polynomial.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (1.3), p. 2, for substitution of a point and transport of coefficients in a polynomial ring. The pinned identity compares this substitution with rational evaluation after a map from a commutative semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RatFunc.eval_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/AsPolynomial.lean#L172 "RatFunc.eval_algebraMap").
