# Specializing a normalized generator at zero

Let $K$ be a field of characteristic zero and let $A=K[x,y]$. Let $p\in A$ be nonconstant. Suppose a $K$-algebra automorphism $\sigma$ of $A$ and a polynomial $q\in A$ satisfy $\sigma(p)=x+yq$. For the $K$-algebra endomorphism $e$ given by $e(x)=x$ and $e(y)=0$, one has

$$
(e\circ\sigma)(p)=x.
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md): characteristic zero.
- [Multivariate polynomials over a commutative semiring](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Polynomial substitution as an algebra homomorphism](substitution-as-an-algebra-map.md)

## Proof depends on

- Evaluation of a polynomial substitution on the variables and preservation of sums and products by an algebra homomorphism.
- Composition of algebra homomorphisms in the order $(u\circ v)(a)=u(v(a))$.

## Sources

- Vladimir Shpilrain and Jie-Tai Yu, [*Polynomial retracts and the Jacobian conjecture*](https://shpilrain.ccny.cuny.edu/retracts.pdf), *Transactions of the American Mathematical Society* **352** (2000), no. 1, 477–484, §2, proof of Corollary 1.2, part (1), p. 480.
- Shpilrain and Yu, [*Polynomial Retracts and the Jacobian Conjecture*](https://arxiv.org/pdf/math/9701210v1), arXiv:math/9701210v1 (1997), §2, proof of Corollary 1.2, part (1), p. 5.
- Mathlib: [MvPolynomial.aeval_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L589 "MvPolynomial.aeval_X") for specialization on each variable.
