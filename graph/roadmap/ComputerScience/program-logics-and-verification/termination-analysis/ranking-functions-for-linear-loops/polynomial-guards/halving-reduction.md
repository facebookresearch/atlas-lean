# The halving loop of a polynomial terminates on integer inputs exactly when the polynomial has no integer root

Let $f\in\mathbb Z[x_1,\ldots,x_n]$ with $n\ge 1$. Its *halving loop* has state $(x,t)\in\mathbb Q^n\times\mathbb Q$, update matrix $A=\operatorname{diag}(1,\ldots,1,1/2)$, which keeps $x$ and halves $t$, and the single guard polynomial

$$
P(x,t)=t-f(x)^2.
$$

For **each** comparison $s$ (strict $>$ or non-strict $\ge$), the halving loop satisfies $T_s$, that is, it terminates on every integer input $(x,t)\in\mathbb Z^{n+1}$, if and only if $f$ has no root in $\mathbb Z^n$. The statement concerns termination on all integer inputs, not on one given input. The zero polynomial has a root, and a nonzero constant has none.

## Depends on

- [Termination on integer inputs for a linear loop with polynomial guards](termination-on-integer-inputs.md)
- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

None.

## Expansion

The only source read for this page is the arXiv version of Xia and Zhang, §2, loop $P_2$, Lemma 1 and its proof, and the $P'_2$ paragraph before Theorem 2, p. 3. Its arXiv listing gives no journal reference, and the journal edition was not read, so the page stays planned until a published edition of Lemma 1 and of the $P'_2$ paragraph is read at exact locators. The argument of that version: a root $y$ gives the input $(y,1)$, on which the guard value after $k$ steps is $2^{-k}>0$; without a root, $f(x)^2\ge 1$ at every integer point, and since $2^{-k}t$ tends to zero the guard value eventually becomes negative, which stops both comparisons.

## Sources

- Bican Xia and Zhihai Zhang, [*Termination of Linear Programs with Nonlinear Constraints*](https://arxiv.org/pdf/0904.3588v1), arXiv:0904.3588v1 (2009), §2, Definition 1, loop $P_2$, Lemma 1 and its proof, and the $P'_2$ paragraph before Theorem 2, pp. 2–3. The equivalence concerns termination over the whole input domain. Journal version: [*Journal of Symbolic Computation* 45(11) (2010), 1234–1249](https://doi.org/10.1016/j.jsc.2010.06.006) (not read; unverified).
- Mathlib v4.36.0, [geometric decay](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Basic.lean#L189-L198), for the limit in Lemma 1.
