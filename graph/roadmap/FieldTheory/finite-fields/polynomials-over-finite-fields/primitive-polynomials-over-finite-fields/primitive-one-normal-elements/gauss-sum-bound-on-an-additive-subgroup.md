# A Gauss sum bound on an additive subgroup

Let $E$ be a finite field, $\chi:E^\times\to\mathbb C^\times$ a nontrivial multiplicative character extended by $\chi(0)=0$, $V$ an additive subgroup of $E$, and $\psi:V\to\mathbb C^\times$ any additive character of $V$, trivial or not. Then

$$
\Bigl|\sum_{x\in V}\chi(x)\psi(x)\Bigr|\le|E|^{1/2}.
$$

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md): finite fields.
- [The multiplicative character structure on a monoid](../../../../../NumberTheory/exponential-sums/multiplicative-characters-extended-by-zero/the-multiplicative-character-structure-on-a-mono.md): multiplicative characters extended by zero.
- [Pairing additive and multiplicative characters in a sum](../../../../../NumberTheory/exponential-sums/gauss-sums-of-characters/pairing-additive-and-multiplicative-characters-i.md): additive characters and Gauss sums.

## Proof depends on

- A finite abelian group has exactly as many complex additive characters as elements (Mathlib, `AddChar.card_eq`).
- For a finite abelian group $k$, $\sum_\eta\eta(y)=|k|\,\mathbf 1_{y=0}$ over its complex additive characters (Mathlib, `AddChar.sum_apply_eq_ite`).
- The magnitude of a finite-field Gauss sum: $\sqrt{|E|}$ for nontrivial $\chi$ and $\psi$, and $0$ for nontrivial $\chi$ and trivial $\psi$ (main, `FiniteField.norm_gaussSum_cases`).
- [Inducing a homomorphism on a quotient group](../../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/inducing-a-homomorphism-on-a-quotient-group.md): a homomorphism trivial on a subgroup induces a homomorphism on the quotient.
- [First isomorphism theorem for groups](../../../../../GroupTheory/group-basics/first-isomorphism-groups.md): the first isomorphism theorem.
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../../GroupTheory/group-basics/lagrange-theorem.md): Lagrange's theorem, $|E|=|V|\,|E/V|$.
- Exchanging two finite sums (Mathlib, `Finset.sum_comm`).
- The norm of a finite sum is at most the sum of the norms (Mathlib, `norm_sum_le`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
