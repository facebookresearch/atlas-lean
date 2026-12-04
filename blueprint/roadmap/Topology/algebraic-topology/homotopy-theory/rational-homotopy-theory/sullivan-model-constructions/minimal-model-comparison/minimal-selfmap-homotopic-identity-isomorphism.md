# A minimal selfmap homotopic to the identity is an isomorphism

For a finite-type nilpotent minimal Sullivan algebra $M$, every cochain-algebra selfmap $h:M\to M$ Sullivan homotopic to the identity is a cochain-algebra isomorphism. In a degree-ordered generator basis it has the form $h(v_i)=v_i+$ a polynomial in earlier generators.

## Proof sketch

Use the correction bound for a homotopy from the identity to $h$. Inductively $Q(h)(v_i)-v_i$ is in the span of earlier same-degree generators, because the images of those earlier generators already have that triangular form. The remaining decomposable part of $h(v_i)-v_i$ uses only generators of smaller degree, which are also earlier. Thus $h$ is a triangular generator change. The existing triangular-change theorem gives a graded-algebra inverse. Applying the injective map $h$ to the two possible differential composites shows that this inverse commutes with $d$, so it is a cochain-algebra inverse.

## Depends on

- [Minimal Sullivan algebras](../../minimal-sullivan-algebra.md)
- [Sullivan homotopy relative to the base](../homotopy-and-lifting/source-cochain-algebra-homotopy.md)

## Proof depends on

- [Ordering minimal generators by degree](degree-ordered-minimal-generators.md)
- [Cylinder corrections on indecomposables](cylinder-correction-indecomposable-bound.md)
- [Changing free generators by earlier terms](../cylinders-and-contractible-pairs/triangular-generator-change.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §2 minimality pp278–281; cylinder Proposition 3.2 pp283–284; §5 comparison pp288–290 and §6 homotopy-unipotent discussion pp292–294; explicit triangular proof with these source inputs.
