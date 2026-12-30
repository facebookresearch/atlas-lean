# Quasi-finite subfields of an algebraically closed field

A field is *quasi-finite* if it is perfect and its absolute Galois group is isomorphic, as a topological group, to the profinite completion $\hat{\mathbb Z}$ of the integers. Finite fields are quasi-finite.

1. Every algebraically closed field $k$ of characteristic $p > 0$ has a quasi-finite subfield $k_0$ such that $k$ is an algebraic closure of $k_0$.
2. Every finite extension of a quasi-finite field is quasi-finite.

## Depends on

- The Krull topology on the Galois group of an algebraic extension, for which the subgroups that fix a finite extension form a basis of neighbourhoods of the identity (`krullTopology` in Mathlib), for absolute Galois groups

## Proof depends on

- [The fixed field of an automorphism of an algebraically closed field with finite orbits](fixed-field-of-an-automorphism-with-finite-orbits.md), for the first item and for finite fields
- [Extending the Frobenius to an algebraically closed field with finite orbits](extending-the-frobenius-with-finite-orbits.md), for the automorphism in the first item
- [Subgroups of finite index in the profinite integers](../../../GroupTheory/profinite-and-topological-groups/subgroups-of-finite-index-in-the-profinite-integers.md), which also gives the definition of $\hat{\mathbb Z}$ as an inverse limit used here
- [The closure of a Galois subgroup is the fixing group of its fixed field](topological-closure-eq-fixing-subgroup-f.md)
- [Every algebraically independent set extends to a transcendence basis](../../transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-set-extends-to-a-transcendence-basis.md)
- The group that fixes a finite extension $k_1$ of $k_0$ in an algebraic closure is open (`IntermediateField.fixingSubgroup_isOpen` in Mathlib), and if it is also normal, then $k_1$ is Galois over $k_0$ and its index is $[k_1:k_0]$ (see the Krull correspondence on the page on the [fixed field of an automorphism](fixed-field-of-an-automorphism-with-finite-orbits.md)), and with the subspace topology it is isomorphic, as a topological group, to the Galois group of the algebraic closure over $k_1$ with its own Krull topology (`IntermediateField.fixingSubgroupContinuousMulEquiv` in the module `MathlibExt.FieldTheory.Galois.IntermediateFieldProfiniteGalEquiv`)
- [Separability of algebraic extensions of a perfect field](../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/algebraic-extensions-of-perfect-fields.md)
- [Automorphisms of a subfield of an algebraically closed field extend](../../transcendental-extensions/extending-automorphisms-through-transcendence-ba/exists-ring-equiv-restrict-eq.md), for the extension of the automorphism to k

## Expansion

The fixed field of an automorphism has a page of its own, with a criterion for the closure of its powers to be isomorphic to $\hat{\mathbb Z}$, and so have the automorphism and the subgroups of $\hat{\mathbb Z}$. No further steps need pages. A source check compares the first item with the exercise in the cited book.

## Sources

- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979, Exercise 3, p. 192, for the first item as the draft attributes it, as cited in the book draft of J.-M. Fontaine and Y. Ouyang on $p$-adic Galois representations, proof of
  Proposition 1.85, p. 33 (not read; unverified). The form given here and its proof are derived here.
