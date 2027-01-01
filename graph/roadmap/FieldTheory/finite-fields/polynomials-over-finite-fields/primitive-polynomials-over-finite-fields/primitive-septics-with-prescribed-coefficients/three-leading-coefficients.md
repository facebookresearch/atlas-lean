# Prescribing three coefficients of a primitive septic

Let $q=p^e$, where $p\ge 5$ is prime and $e\ge 1$. Suppose $q>361$. For each ordered triple $(A,B,C)\in\mathbb F_q^3$ there are $d_3,d_2,d_1,d_0\in\mathbb F_q$ for which

$$f(X)=X^7+AX^6+BX^5+CX^4+d_3X^3+d_2X^2+d_1X+d_0$$

is primitive: $f$ is irreducible and a root in $\mathbb F_{q^7}$ generates $\mathbb F_{q^7}^{\times}$. The triple $(0,0,0)$ is allowed. This is Mills's degree-seven conclusion in §8(2); the bound on $q$ is sufficient, not asserted to be necessary.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the finite fields. Section 4 of [Field theory reading route](../../../../extensions-and-closure/field-theory-reading-route.md) describes their extensions and the Frobenius action; the conjugate roots have the same multiplicative order.
- [Primitive polynomial over a finite field](../is-primitive-polynomial.md) uses the class of $X$ in $\mathbb F_q[X]/(f)$: for a monic irreducible septic this quotient is a field with $q^7$ elements, and primitivity asks that the class have order $q^7-1$.

## Proof depends on


Write $s_j=\operatorname{Tr}_{\mathbb F_{q^7}/\mathbb F_q}(\alpha^j)$, the sum of the Frobenius conjugates of $\alpha^j$ (`FiniteField.algebraMap_trace_eq_sum_pow`). A primitive $\alpha$ generates the extension, so its minimal polynomial is the characteristic polynomial of multiplication by $\alpha$ on the seven-dimensional base-field vector space.

- With the displayed plus signs, Mills's Theorem 2.3 gives $s_1=-A$, $s_2=A^2-2B$ and $s_3=-A^3+3AB-3C$ (compare [Newton's trace identities for the characteristic polynomial](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/newton-s-identities-for-traces-of-matrix-powers/newton-s-identities/trace-cayley-hamilton-newton.md)); since $2$ and $3$ are invertible in $\mathbb F_q$, this correspondence between triples goes both ways.
- Additive characters impose the three trace conditions, multiplicative characters test power freeness, and the complementary-divisor sieve recalled in Theorem 3.3 bounds from below the count with full multiplicative order (§3, pp. 5–6).
- For degree seven, the sieve and finite checks in §8(2), Tables 13–17, leave possible exceptions only up to $269$ for the zero trace triple and up to $361$ for the nonzero triples, so neither list meets the stated range.
- [The septics' prescribed power-trace count](septic-prescribed-trace-count.md)
- [Character-sum formula for the septic trace count](septic-trace-count-character-sum.md)
- [Three power traces determine the leading coefficients of a septic minimal polynomial](septic-coefficients-from-power-traces.md)

## Expansion

Prove $N(q^7-1)>0$ for every prescribed power-trace triple when $q>361$. Starting from the character-sum identity, establish the estimates and complementary-divisor sieve bounds and verify the degree-seven thresholds and finite eliminations in Tables 13–17. Treat the zero and nonzero triples separately: the remaining possible exceptions are bounded by $269$ and $361$, respectively. Then choose a full-order element with the traces corresponding to $(A,B,C)$, show that its minimal polynomial has degree seven and is primitive, and apply the coefficient identities.

## Related results

- [Prescribing the two traces in degree at least five](https://github.com/facebookresearch/atlas-lean/blob/0fae874f0bd49725ca8f73ff2ac9c85eecb9dda8/graph/roadmap/FieldTheory/finite-fields/primitive-polynomials-over-finite-fields/prescribed-traces-for-primitive-reciprocal-sums/existence-and-exception.md) (#38044) prescribes traces of an element and its inverse and requires their sum to be primitive.
- [Trace sets for finite-field elements of half the full multiplicative order](https://github.com/facebookresearch/atlas-lean/blob/856ee552cdd49134a660711bbd23688fcd1ee743/graph/roadmap/FieldTheory/finite-fields/primitive-polynomials-over-finite-fields/traces-of-two-primitive-elements/trace-set-by-degree.md) (#48973) concerns one trace at half order, not three power traces at full order.

## Sources

- Donald Mills, *Existence of primitive polynomials with three coefficients prescribed*, *JP Journal of Algebra, Number Theory and Applications* **4** (2004), no. 1, 1–22; Zbl 1057.11065. Locators for [arXiv:math/0305383v1](https://arxiv.org/abs/math/0305383v1): primitivity, p. 1; coefficient convention and Theorem 2.3, pp. 2, 4–5; character count and sieve, pp. 5–6; degree seven, §8(2), pp. 27–30, Tables 13–17.
