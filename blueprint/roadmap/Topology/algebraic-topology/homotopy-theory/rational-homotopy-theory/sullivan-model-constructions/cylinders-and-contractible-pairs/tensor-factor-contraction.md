# Contracting a tensor factor with its sign

Let $A$ be a nonnegative commutative rational cochain algebra and $h$ the contraction of $P_m$. The maps $i:A\to A\otimes P_m$ and $\pi:A\otimes P_m\to A$ include the unit and apply the augmentation. The degree $-1$ map

$$
H(a\otimes z)=(-1)^{|a|}a\otimes h(z)
$$

satisfies $dH+Hd=\mathrm{id}-i\pi$. It contracts $\ker\pi$, and $\pi$ and $i$ induce inverse isomorphisms on ordinary cohomology.

The same contraction equation and cohomology conclusions hold for integer-graded commutative cochain algebras $A$. The sign is $(-1)^{|a|}$ for an integer degree; no lower degree bound enters the cancellation.

## Proof sketch

Expand $dH$ and $Hd$ using the tensor differential. The two terms involving $da\otimes h(z)$ cancel; the remaining terms are $a\otimes(dh+hd)(z)$. The contraction preserves the augmentation kernel. For a cocycle $x$, the identity says $x-i\pi x=dHx$; for a cocycle in the kernel it says $x=dHx$. These two cycle computations prove the cohomology assertions.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)

- [The tensor product of commutative cochain algebras](graded-tensor-cochain-algebra.md)
- [An explicit contraction of a generator pair](contractible-pair-contraction.md)
- [Quasi-isomorphisms of homological complexes](../../../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/quasi-isomorphism-of-complexes.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 2.3 pp282–283, contraction commuting up to sign with base multiplication; Proposition 1.1 p277.
