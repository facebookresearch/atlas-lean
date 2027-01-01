# Fingerprinting with irreducible polynomials

Rabin's fingerprinting: a bit string is identified by its residue modulo a randomly chosen
irreducible polynomial of degree $k$ over $\mathbb{Z}_2$. The error analysis is a count: a nonzero
polynomial of degree $D$ has at most $D/k$ irreducible factors of degree $k$, while there are
$(2^k - 2)/k$ irreducible polynomials of prime degree $k$ to choose from.

- [Cubic trace and norm fibers](cubic-trace-and-norm-fibers/README.md)
- [Monic irreducible polynomials of prime degree over Z/pZ](ncard-monic-irreducible-mul-of-prime.md)
- [Odd multiplicative order modulo irreducible polynomials of odd degree](odd-order-modulo-irreducible-polynomials-of-odd-degree.md)
- [Monic irreducible polynomials of prime degree over Z2](ncard-monic-irreducible-zmod-two-of-prim.md)
- [Vanishing trace and reciprocal trace](vanishing-trace-and-reciprocal-trace/README.md)
- [Prescribed trace and subtrace](prescribed-trace-and-subtrace/README.md)
- [At most deg H / k irreducible factors of degree k](card-filter-dvd-mul-le-nat-degree.md)
- [Binomial factors of roots of unity](binomial-factors-of-roots-of-unity/README.md)
- [The fingerprint error count](card-filter-exists-dvd-mul-le-sum-nat-de.md)
- [Noncyclic symmetries of irreducible polynomials](noncyclic-symmetries-of-irreducible-polynomials/README.md)
- [Irreducibility after a cubic substitution](irreducibility-after-a-cubic-substitution/README.md)

## Polynomial composition

- [Dynamically irreducible quadratic families](dynamically-irreducible-quadratic-families/README.md)

## Related topics

- [Regular language of irreducible compositions](regular-language-of-irreducible-compositions/README.md): recognizing which words in monic quadratics represent irreducible polynomials.
- [Rabin–Karp algorithm](../../../../ComputerScience/string-algorithms/rabin-karp-algorithm/README.md): string matching with fingerprints modulo an integer, here in
  the deterministic form that checks every fingerprint match, so it needs no error bound.
- [Searching for irreducible polynomials over GF(2)](../searching-for-irreducible-polynomials-over-gf-2/README.md):
  a deterministic way to find one modulus of each degree, where Rabin draws a random one.
- Schwartz–Zippel lemma: the dual counting bound, for a random evaluation point instead of a random modulus.
- [Odd order of a root and of the variable modulo its minimal polynomial](odd-order-root-and-minimal-polynomial.md)
- [Counting elements of odd multiplicative order in a finite field](odd-order-element-count-in-finite-field.md)
- [Möbius inversion for odd-order elements of exact field degree](odd-order-elements-of-exact-field-degree.md)
