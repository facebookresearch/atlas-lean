# A discriminant test for quaternion division in an odd tower

Let $F$ be a quadratic number field, let $\Delta_F$ denote its field discriminant, and let $h_F$ be its ideal class number. Fix an odd prime $\ell$. Consider a number field $K$ containing $F$ in either of these two settings:

1. $K/\mathbb Q$ is Galois with dihedral group of order $2\ell$, and $[K:F]=\ell$.
2. $\ell\mid h_F$ and $K/F$ is an unramified abelian extension of degree $\ell^n$ for some integer $n\ge 1$.

Let $p$ and $q$ be distinct positive odd primes. Assume that at least one of them is $1$ modulo $4$, and that $\left(\frac{p}{q}\right)=-1$. Write $H_K(p,q)$ for the quaternion algebra over $K$ with basis $1,i,j,ij$ and defining relations $i^2=p$, $j^2=q$ and $ij=-ji$.

**Theorem.** Every nonzero element of $H_K(p,q)$ is invertible if and only if

$$
\left(\frac{\Delta_F}{p}\right)=1
\quad\text{or}\quad
\left(\frac{\Delta_F}{q}\right)=1.
$$

The symbols are Legendre symbols. Either equality suffices; a prime dividing $\Delta_F$ gives symbol zero, not one. The discriminant in the test is that of $F$, though the algebra in the conclusion has scalars in $K$.

## Depends on

- [The discriminant of a quadratic field](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/discr-eq-of-sq-eq.md) specifies the integer $\Delta_F$ used in both [Legendre symbol](../../../../NumberTheory/congruences/power-residues-reciprocity/legendre-symbol-and-euler-s-criterion/legendre-symbol.md) tests.
- [Four equivalent characterizations of finite Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md) supplies the field-extension convention, and [Dihedral group](../../../../GroupTheory/group-basics/products-and-standard-examples/dihedral-group.md) fixes the order convention in the first case.
- [The class group of a number field is finite](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/class-group-finite.md) gives finiteness of $\mathrm{Cl}(\mathcal O_F)$, whose cardinality is $h_F$ (`NumberField.classNumber`); [Everywhere unramified extension](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/class-field-towers/is-everywhere-unramified.md) describes the unramified condition on $K/F$.
- As in [Splitting of $H_{a,b}$ by the Hilbert symbol](../nonempty-alg-equiv-matrix-iff-hilbert-sy.md), splitting over a field $E$ means that the quaternion algebra is isomorphic as an $E$-algebra to $M_2(E)$.
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Matrix and division tests for a quaternion algebra](matrix-and-division-tests.md)
- [Splitting a division quaternion algebra over a local extension](splitting-over-a-local-extension.md)
- [Splitting over global fields and quadratic embeddings](splitting-and-quadratic-embeddings.md)
- [The ramified primes of the quaternion algebra $H_{a,b}$](../quaternion-algebra-ramified-primes.md)
- [Ramification of $H_{a,b}$ at a prime is detected by the Hilbert symbol](../ramification-and-the-hilbert-symbol.md)
- [Formula for the $p$-adic Hilbert symbol at an odd prime](../../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/odd-formula/eq-formula-of-ne-two.md)
- [Quadratic reciprocity with a prime congruent to one modulo four](../../../../NumberTheory/congruences/power-residues-reciprocity/reciprocity-with-a-prime-one-modulo-four.md)
- [Formula for the $2$-adic Hilbert symbol](../../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/two-formula/eq-formula-two.md)
- [Sign rule for the real Hilbert symbol](../../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/the-real-hilbert-symbol/eq-neg-one-iff-both-neg.md)
- [Decomposition of rational primes in a quadratic field](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md)
- [Kronecker symbol at a prime](../../../../NumberTheory/congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-at-prime.md)
- Central simplicity of the quaternion presentation with nonzero parameters in characteristic zero (Voight, Proposition 7.6.1), not just the dimension of its underlying vector space.
- [Tensor products with a central simple algebra are simple](../../tensor-products-with-central-simple-algebras-are-simple.md)
- The center after scalar extension (Voight, Proposition 7.5.3(a)) and the extension of a vector space basis to a basis over the larger field.
- [Base change to a finite completion as a product of completions](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/the-finite-place-completion-tensor-product/completion-tensor-product-alg-equiv.md) for finite places of number fields.
- The completion product at an arbitrary place in a finite separable extension (Voight, (14.4.5)), and dimension of a finite product of vector spaces.

## Expansion

Work out the ramified places of the rational algebra in Lemma 2.5(iii), checking the odd, dyadic and real places separately. Then formalize the quadratic-field test of Proposition 2.6 using the decomposition of primes and the quadratic case of the global splitting criterion. Account for primes dividing the discriminant.

For the odd-degree step of Remark 3.1, attributed there to an exercise of T. Y. Lam, specialize to the number fields in Proposition 3.6. Identify the scalar extension using the basis $1,i,j,ij$ and the same multiplication table. Check simplicity, center $K$ and dimension four separately. For a ramified place $v$ of the division algebra over $F$, compute $\sum_{w\mid v}[K_w:F_v]=[K:F]$ by taking dimensions of the completion product. Check oddness in each tower and use just one odd summand in the local splitting test. Treat the initially split case by extending matrix units.

## Related results

- [A quaternion is invertible exactly when its norm is nonzero](../invertibility-by-the-symbol-algebra-norm.md)
- [Quaternion algebras with isotropic norm form split](../nonempty-alg-equiv-matrix-of-norm-form-e.md)

## Sources

- Vincenzo Acciaro, Diana Savin, Mohammed Taous and Abdelkader Zekhnini, [*On quaternion algebras over some extensions of quadratic number fields*](https://arxiv.org/pdf/2004.01040v1), arXiv:2004.01040v1 (2020), §1, p. 1, Proposition 2.4, p. 2, Lemma 2.5(iii) and Proposition 2.6, p. 3, Remark 3.1 and the tower conventions, p. 4, and Proposition 3.6 and proof, pp. 4–5. These locators describe the original test and its proposed breakdown. The [listing](https://arxiv.org/abs/2004.01040v1) records no journal reference or acceptance notice.
- Vincenzo Acciaro, Diana Savin, Mohammed Taous and Abdelkader Zekhnini, [*On quaternion algebras over some extensions of quadratic number fields*](https://doi.org/10.1007/s40590-021-00365-9), *Bol. Soc. Mat. Mex.* (3) **27** (2021), no. 3, Paper 59 (not read; unverified).
- John Voight, [*Quaternion algebras*](https://jvoight.github.io/quat-book-v1.0.5.pdf), stable post-publication version 1.0.5 (10 January 2024), Proposition 7.5.3(a)–(b), p. 104, on centers and simplicity, Propositions 7.6.1–7.6.2, pp. 105–106, on quaternion algebras, (14.4.5) and the identification of places, pp. 219–220, for the completion product, and Proposition 13.4.4, pp. 202–203, Corollary 14.6.5 and Proposition 14.6.7, pp. 223–224, for the splitting criteria.
- Mathlib: [NumberField.classNumber](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/ClassNumber.lean#L65 "NumberField.classNumber") for the class number, [QuaternionAlgebra.finrank_eq_four](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L533 "QuaternionAlgebra.finrank_eq_four") for the dimension with parameters $p,0,q$, [legendreSym.eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/Basic.lean#L144 "legendreSym.eq_zero_iff") for the zero residue and [Odd.pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Parity.lean#L147 "Odd.pow") for the degree in the second tower.
