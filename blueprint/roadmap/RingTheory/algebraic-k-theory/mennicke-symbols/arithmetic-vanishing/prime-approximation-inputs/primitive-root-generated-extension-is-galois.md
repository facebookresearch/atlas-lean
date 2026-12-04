# A primitive-root generated extension is finite Galois

Let $F$ be a number field, $m\ge1$, and $\zeta$ a primitive $m$-th root of unity in an algebraic closure. The extension $F(\zeta)/F$ is finite Galois. Its automorphism group embeds in $(\mathbb Z/m\mathbb Z)^\times$ by $\sigma(\zeta)=\zeta^{a_\sigma}$, so it is abelian. If $F$ has no primitive $m$-th root, this extension is nontrivial.

## Proof sketch

The generator is a root of the monic polynomial $X^m-1$, giving finite degree. Its roots are precisely the powers of $\zeta$, all lying in $F(\zeta)$; its derivative $mX^{m-1}$ is coprime to it in characteristic zero. Thus $F(\zeta)$ is its separable splitting field. A base-field automorphism sends the generator to a primitive root, hence to $\zeta^a$ with $a$ invertible modulo $m$. This assignment is an injective homomorphism because $\zeta$ generates the extension. Degree one would put $\zeta$ in $F$.

## Depends on



## Proof depends on

- [Four equivalent characterizations of finite Galois extensions](../../../../../FieldTheory/galois-theory/galois-extension-characterization.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), (A.8), printed pp.82–83, cyclotomic extension used in the noncongruence argument; finite Galois/abelian input derived explicitly.
- Mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Cyclotomic/Basic.lean#L487), IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension; actual declaration and hypotheses read.
- Mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Cyclotomic/Basic.lean#L415), IsCyclotomicExtension.finiteDimensional; actual declaration and hypotheses read.
- Mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Cyclotomic/Basic.lean#L563), IsCyclotomicExtension.isGalois; actual declaration and hypotheses read.
