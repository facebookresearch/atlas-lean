# Frobenius coordinates of the trace hyperplane

Let $q$ be a prime power, $n\ge 2$, $F=\mathbb F_q\subset E=\mathbb F_{q^n}$, $\sigma(x)=x^q$, and $f(\sigma)x=\sum_if_ix^{q^i}$ for $f=\sum_if_iX^i\in F[X]$. Put $D=1+X+\cdots+X^{n-1}$ and $V=\{x\in E:D(\sigma)x=0\}$. Then $D(\sigma)x=\operatorname{Tr}_{E/F}(x)$, and there is an $F$-linear bijection $\Phi:F[X]/(D)\to V$ with $f(\sigma)\Phi(b)=\Phi(fb)$ for all $f\in F[X]$; in particular $\dim_FV=n-1$.

For a monic irreducible factor $P$ of $D$, write $k_P=F[X]/(P)$, a field with $q^{\deg P}$ elements, and $\pi_P:V\to k_P$ for $\pi_P(\Phi(b))=b\bmod P$. Then $\pi_P$ is $F$-linear, $(D/P)(\sigma)x=0$ exactly when $\pi_P(x)=0$, and for every set $T$ of distinct monic irreducible factors of $D$ the map $x\mapsto(\pi_P(x))_{P\in T}$ from $V$ to $\prod_{P\in T}k_P$ is surjective.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md): finite fields.
- [Frobenius annihilators and the dimension of a conjugate span](frobenius-annihilator.md): the action $f(\sigma)x$ of polynomials in Frobenius.
- [The polynomial ring over a unique factorization domain is a unique factorization domain](../../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md): unique factorization in $F[X]$, for the irreducible factors of $D$.

## Proof depends on

- [Summing the Frobenius iterates of a field element](../../../structure-of-finite-fields/trace-as-a-sum-of-frobenius-powers/summing-the-frobenius-iterates-of-a-field-elemen.md): the trace of a finite-field extension is the sum of the Frobenius iterates, $\operatorname{Tr}(x)=\sum_{i<n}x^{q^i}$.
- [Normal basis theorem](../../../../galois-theory/finite-galois-extensions/normal-basis-theorem.md): existence of a normal element $\theta$.
- [Normal basis coordinates turn Frobenius into rotation](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/normal-basis-map-bijective-frobenius.md): the coordinates $a\mapsto\sum_ia_i\theta^{q^i}$ give a bijection $F^n\to E$ on which $\sigma$ acts by rotation.
- [Degree gives Euclidean division over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md): division with remainder in $F[X]$.
- [Quotient ring of a commutative ring by an ideal](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md): quotient rings $F[X]/(f)$.
- For a nonzero polynomial $f$, the quotient $F[X]/(f)$ has dimension $\deg f$ over $F$ (Mathlib, `finrank_quotient_span_eq_natDegree`), so $k_P$ has $q^{\deg P}$ elements and $\dim_F F[X]/(D)=n-1$.
- [The quotient by a monic irreducible polynomial is a field of degree equal to its degree](../../../../extensions-and-closure/algebraic-extensions-and-degree/quotient-by-irreducible-polynomial-degree.md): for irreducible $P$, the quotient $k_P=F[X]/(P)$ is a field.
- [Size of a finite vector space](../../../../../Algebra/zeros-of-polynomials/trinomial-root-counts-over-finite-fields/size-of-a-finite-vector-space.md): a vector space of dimension $d$ over a field with $q$ elements has $q^d$ elements.
- [Chinese remainder theorem for pairwise comaximal ideals](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md): the Chinese remainder theorem for pairwise coprime ideals.
- Distinct monic irreducible polynomials generate coprime ideals of $F[X]$ (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
