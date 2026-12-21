# First repetition among the critical images of a stable quadratic

Let $q$ be an odd prime power and let $f(X)=aX^2+bX+c$ with $a,b,c\in\mathbb F_q$ and $a\ne0$. Set $f^{\circ 0}(X)=X$ and $f^{\circ(n+1)}=f\circ f^{\circ n}$. Assume that $f$ is **stable**: for each $n\ge1$, the polynomial $f^{\circ n}$ is irreducible in $\mathbb F_q[X]$.

The critical point is $\gamma=-b/(2a)$, the zero of $f'$. Write $x_n=f^{\circ n}(\gamma)$. In the sequence $x_1,x_2,\ldots$, let $t_f$ be the index of the first term equal to an earlier term:

$$
t_f=\min\{t\ge2:\ \exists s,\ 1\le s<t\ \text{and}\ x_s=x_t\}.
$$

The minimum exists because $\mathbb F_q$ is finite. Comparison starts at $x_1=f(\gamma)$; $x_0=\gamma$ is not among the earlier terms in this definition.

Ostafe and Shparlinski prove that $t_f=O(q^{3/4})$. In other words, there is an absolute constant $C>0$ such that $t_f\le Cq^{3/4}$ for every such $q$ and every such $f$. The quantity bounded is the first repetition index, not the length of the eventual cycle alone.

## Depends on

- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Substitution of one univariate polynomial into another](../../functional-decomposition-of-polynomials/composition.md)
- [Irreducible elements in a monoid](../../../../divisibility-and-gcd/irreducible-elements.md)
- [Finitely many critical values](../finite-set-of-critical-value.md)
- [Polynomial stability under iteration](stability-under-iteration.md)
- [First repeat of a positive-index critical image](positive-index-critical-repeat.md)

## Proof depends on

- [A map to a smaller finite set has a collision](../../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md): existence of a repeated value.
- [Bounding the number of critical images by consecutive nonsquare tests](critical-images-pass-nonsquare-tests.md): the count under the nonsquare hypothesis.
- [Character-product formula for consecutive nonsquare tests](nonsquare-test-count-identity.md): the rational product formula for the test count.
- [A finite product of differences as a sum over subsets](../../../../big-operators/finite-sums-and-products-in-rings/product-of-differences-as-a-sum-over-subsets.md): the signed subset expansion of the product over tests.

## Expansion

- The Jones–Boston square-class criterion for the critical images with an arbitrary nonzero leading coefficient, including the correct normalization for the nonsquare tests.
- The empty-subset contribution, the distinct degrees and irreducibility of the iterates, and the exclusion of constant multiples of squares among the nonempty products of distinct iterates.
- The Weil bound $O(2^K\sqrt q)$ for each nonempty subset's character sum, where $K\ge 1$ is the number of consecutive tests.
- The uniform estimate $|T_K|=q/2^K+O(2^K\sqrt q)$ for the set $T_K$ of field elements passing those tests.
- The bound on $t_f$ for $2^K\le q^{1/4}<2^{K+1}$ with $K\ge 1$, and a separate bound for the small fields with $K=0$.

## Sources

**Support gap (2026-12-21).** The journal article and the authors’ version below are unread, and no proof is linked for the uniform bound. The bound remains on hold pending a checked source or proof for all the stated hypotheses.

- Alina Ostafe and Igor E. Shparlinski, [*On the length of critical orbits of stable quadratic polynomials*](https://doi.org/10.1090/S0002-9939-10-10404-3), *Proceedings of the American Mathematical Society* **138** (2010), no. 8, 2653–2656 (not read; unverified).
- The same authors, arXiv:0909.3972v3, §1, pp. 1–2 (not read; unverified); Theorem 1, p. 2 (not read; unverified); Jones–Boston criterion, pp. 2–3 (not read; unverified); §2, pp. 3–4, equations (1)–(5) (not read; unverified).
