# A radical extension with the roots of unity is cyclic

Let $m\ge1$, let $K$ be a field of characteristic prime to $m$ containing a primitive $m$-th root of unity, and let $a\in K^\times$. For $\alpha^m=a$ in a separable closure, $K(\alpha)/K$ is finite cyclic.

## Proof sketch

The polynomial $X^m-a$ is separable and all its roots are $\zeta\alpha$ with $\zeta\in\mu_m(K)$. Thus $K(\alpha)$ is its finite splitting field and is Galois. An automorphism is determined by $\alpha$ and sends it to $\zeta\alpha$. The resulting injective homomorphism into $\mu_m(K)\subseteq K^\times$ identifies the Galois group with a finite subgroup of field units, which is cyclic.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Cyclic group](../../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [A finite subgroup of the units of an integral domain is cyclic](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Definition immediately before(A.13), printed p.85, explicitly uses the abelian radical extension; the finite cyclic argument is expanded here.
