# First repetition among the critical images of a stable quadratic

Let $q$ be an odd prime power and let $f(X)=aX^2+bX+c$ with $a,b,c\in\mathbb F_q$ and $a\ne0$. Set $f^{\circ 0}(X)=X$ and $f^{\circ(n+1)}=f\circ f^{\circ n}$. Assume that $f$ is **stable**: for each $n\ge1$, the polynomial $f^{\circ n}$ is irreducible in $\mathbb F_q[X]$.

The critical point is $\gamma=-b/(2a)$, the zero of $f'$. Write $x_n=f^{\circ n}(\gamma)$. In the sequence $x_1,x_2,\ldots$, let $t_f$ be the index of the first term equal to an earlier term:

$$
t_f=\min\{t\ge2:\ \exists s,\ 1\le s<t\ \text{and}\ x_s=x_t\}.
$$

The minimum exists because $\mathbb F_q$ is finite. Comparison starts at $x_1=f(\gamma)$; $x_0=\gamma$ is not among the earlier terms in this definition.

Ostafe and Shparlinski prove that $t_f=O(q^{3/4})$. In other words, there is an absolute constant $C>0$ such that $t_f\le Cq^{3/4}$ for every such $q$ and every such $f$. The quantity bounded is the first repetition index, not the length of the eventual cycle alone.

## Depends on


- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md) supplies the finite coefficient field, and [Polynomials in one variable over a semiring](../../polynomial-ring.md) gives the polynomial ring over it.
- [Composition of regular functions](../../../polynomial-maps-between-affine-spaces/comp.md) describes substitution, here in one variable; [Irreducible elements in a monoid](../../../../divisibility-and-gcd/irreducible-elements.md) gives the factorization condition on each iterate in the multiplicative monoid of $\mathbb F_q[X]$.
- [Finitely many critical values](../finite-set-of-critical-value.md) describes a critical value as the image of a zero of the derivative; for this quadratic the derivative is $2aX+b$, so the first value is $f(\gamma)$.
- [Polynomial stability under iteration](stability-under-iteration.md)
- [First repeat of a positive-index critical image](positive-index-critical-repeat.md)

## Proof depends on


- The square-class criterion of Jones and Boston, as recalled in v3 on pp. 2–3, supplies the successive quadratic-character tests used in (1)–(2) to bound $t_f-1$ by a count of field elements.
- The Weil bound for multiplicative character sums, as applied by the authors in (3)–(5) on pp. 3–4 of v3, bounds each nontrivial sum for a product of distinct irreducible iterates by $O(2^K\sqrt q)$, where $K$ is the number of consecutive tests.
- [Bounding the number of critical images by consecutive nonsquare tests](critical-images-pass-nonsquare-tests.md)
- [Character-product formula for consecutive nonsquare tests](nonsquare-test-count-identity.md)

## Expansion

Stability under composition and the first repeat with a positive earlier index are covered by the linked definitions. For the uniform bound over odd-order finite fields, justify the square-class input from the Jones–Boston criterion, accounting for an arbitrary nonzero leading coefficient before applying the consecutive-test reduction. Expand the character product into the trivial sum and sums indexed by nonempty subsets of the iterate indices. Use the distinct degrees and irreducibility of the iterates to show that each nonempty product is not a constant times a square, and apply the Weil bound to obtain the uniform estimate $|T_K|=q/2^K+O(2^K\sqrt q)$. Choose $K$ so that $2^K\le q^{1/4}<2^{K+1}$, using the trivial bound for the small fields where this gives $K=0$, and combine the estimate with the orbit count to bound $t_f$ itself.

## Sources

- Alina Ostafe and Igor E. Shparlinski, [*On the length of critical orbits of stable quadratic polynomials*](https://doi.org/10.1090/S0002-9939-10-10404-3), *Proceedings of the American Mathematical Society* **138** (2010), no. 8, 2653–2656. Locators for [arXiv:0909.3972v3](https://arxiv.org/pdf/0909.3972v3): §1, pp. 1–2 for stability and the orbit conventions; Theorem 1 on p. 2; §2, pp. 3–4 for the proof.
