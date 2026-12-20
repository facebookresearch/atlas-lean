# Uniqueness of the rank and the invariant factors over a principal ideal domain

Let $R$ be a [principal ideal domain](../../RingTheory/factorization-domains/principal-ideal-ring.md) and $M$ a [finitely generated](../../RingTheory/modules/finitely-generated-module.md) $R$-module. Suppose that

$$
M \cong R^r \oplus R/(a_1) \oplus \cdots \oplus R/(a_k) \quad\text{and}\quad M \cong R^s \oplus R/(b_1) \oplus \cdots \oplus R/(b_l),
$$

where all $a_i$ and $b_j$ are nonzero nonunits of $R$, $a_1 \mid a_2 \mid \cdots \mid a_k$ and $b_1 \mid b_2 \mid \cdots \mid b_l$, and $R/(a)$ denotes the [quotient module](quotient-module.md) of $R$ by the [ideal](../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md) $(a)$. Then $r = s$, $k = l$, and $(a_i) = (b_i)$ for every $i$, that is, $a_i$ and $b_i$ are associated.

## Remarks

Explanation, not conclusions of the statement above.

The requirement that the $a_i$ be nonunits is needed, since summands $R/(1) = 0$ could otherwise be added freely.

One proof first identifies the torsion submodule of $M$ with $R/(a_1) \oplus \cdots \oplus R/(a_k)$, so that $M/M_{\mathrm{tors}} \cong R^r \cong R^s$ and $r = s$ by the invariant basis number property; this rank argument is the one cited from Conrad (Lemma 1.1 and Section 4). The torsion part is a residue-layer calculation: for each irreducible $p$ and each $j \ge 0$ the quotient $p^j T / p^{j+1} T$ of $T = M_{\mathrm{tors}}$ is a vector space over the field $R/(p)$, a field because $(p)$ is a nonzero prime ideal, $p$ being prime in the unique factorization domain $R$, whose dimension is the number of indices $i$ with $p^{j+1} \mid a_i$; these numbers determine the exponent of $p$ in every $a_i$ and hence, by unique factorization, each ideal $(a_i)$. Over $\mathbb{Z}$ this is the uniqueness of the invariant factors of a finitely generated abelian group.

## Expansion

Statement prerequisites:

- [Principal ideal ring and principal ideal domain](../../RingTheory/factorization-domains/principal-ideal-ring.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../rings-and-fields/domain.md)
- [Finitely generated module](../../RingTheory/modules/finitely-generated-module.md)
- [Ideal of a ring](../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient module](quotient-module.md)

Proof prerequisites:

- [Torsion submodule](torsion-submodule.md)
- [Nonzero commutative rings have invariant basis number](../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/invariant-basis-number-of-nontrivial-of.md)
- [In a principal ideal domain every nonzero prime ideal is maximal](../../RingTheory/factorization-domains/pid-nonzero-prime-ideal-maximal.md)
- [Every principal ideal domain is a unique factorization domain](../../RingTheory/factorization-domains/principal-ideal-domain-is-unique-factorization-domain.md)

## Sources

- Paul Garrett, *Abstract Algebra*, course notes 2023–24, https://www-users.cse.umn.edu/~garrett/m/algebra/, section 10.1, Theorem 1.0.1, which states the uniqueness of the ideals in the decomposition, and section 28.8, Corollary 8.0.3, which proves the uniqueness of the ideals of aligned bases of a free module and a submodule with exterior powers.
- Keith Conrad, *Modules over a PID*, expository notes, https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf, Lemma 1.1, for the invariant basis number of a nonzero commutative ring, and Section 4, for the torsion submodule of $F \oplus T$.
