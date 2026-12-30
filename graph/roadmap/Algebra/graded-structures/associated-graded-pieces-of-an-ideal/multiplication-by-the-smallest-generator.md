# Multiplication by the smallest generator on the tangent cone

Let $G$ be a numerical semigroup with minimal generators $0<e=n_1<n_2<\cdots<n_d$, $d\ge1$. Let $K$ be a field, $R=K[[t^{n_1},\ldots,t^{n_d}]]$, $\mathfrak m=(t^{n_1},\ldots,t^{n_d})$ and $Q=(t^e)$. For $h\in G$, let $o(h)$ be the greatest number of generators summing to $h$, with repetition allowed and $o(0)=0$.

Let $B=\bigoplus_{j\ge0}\mathfrak m^j/\mathfrak m^{j+1}$ and $z=t^e+\mathfrak m^2\in B_1$. Multiplication by $z$ on $B$ is injective if and only if

$$
o(h+e)=o(h)+1\qquad\text{for every }h\in G.
$$

If $B$ localized at $B_+=\bigoplus_{j>0} B_j$ is Cohen–Macaulay, this equality holds. In that case the least $r\ge0$ with $\mathfrak m^{r+1}=Q\mathfrak m^r$ equals the least $s\ge0$ with $\mathfrak m^{s+1}\subseteq Q$, with $\mathfrak m^0=R$.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Numerical semigroup](../../../NumberTheory/numerical-semigroups/basic/is-numerical-semigroup.md)
- [Numerical Semigroup Multiplicity](../../../NumberTheory/numerical-semigroups/basic/numerical-semigroup-multiplicity.md)
- [Adic associated graded ring](../../../RingTheory/local-rings/filtrations-and-hilbert-samuel-functions/adic-associated-graded/adic-associated-graded.md)
- [Reduction of an ideal](../../../RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/reduction.md)
- [Cohen–Macaulay local ring](../../../RingTheory/local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)

## Proof depends on

- [Factorization lengths and the two reduction indices](orders-and-the-two-semigroup-reduction-indices.md)
- [Adic Symbol eq zero iff](adic-symbol-eq-zero-iff.md)
- [Adic Graded Mul Representative](../../../RingTheory/local-rings/filtrations-and-hilbert-samuel-functions/adic-associated-graded/adic-graded-mul-representative.md)
- [The nilradical is the intersection of prime ideals](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical-intersection-of-primes.md)
- [Depth of a module over a local ring](../../../RingTheory/local-rings/depth-and-regular-sequences/local-depth.md)

## Expansion

Identify the monomial basis in each degree. Show that a nonzero homogeneous element killed by $z$ survives localization and is killed by a power of $B_+$.

## Sources

Derived here. For the two indices in embedding dimension three see Yi-Huang Shen, *Tangent cone of numerical semigroup rings of embedding dimension three*, arXiv:0808.2162v2, pp. 1–2.
