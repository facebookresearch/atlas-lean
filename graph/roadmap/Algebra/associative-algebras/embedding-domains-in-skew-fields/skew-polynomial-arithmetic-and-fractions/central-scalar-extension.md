# Extending a skew Laurent ring over its center

Let $K$ be a field and let $\sigma$ be an automorphism of $K$ of finite order $r$. Write $F=\{a\in K:\sigma(a)=a\}$ and $Y=X^r$. In the skew Laurent ring $A=K[X^{\pm1};\sigma]$ the rule is $Xa=\sigma(a)X$ for $a\in K$. Its center is $Z=F[Y,Y^{-1}]$.

Put $E=\operatorname{Frac}(Z)$. The **central scalar extension** of $A$ to $E$ is the ring

$$
Q=E\otimes_Z A,\qquad
(u\otimes f)(v\otimes g)=uv\otimes fg
\quad (u,v\in E,\ f,g\in A).
$$

Here $Z$ acts on $A$ by multiplication. Write $\iota:A\to Q$ for the canonical ring map $f\mapsto 1\otimes f$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Subfield](../../../rings-and-fields/subfield.md)
- [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [Fraction classes of an integral domain form a field](../../../rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

None; this is a definition.

## Sources

- Xavier Caruso, [*A theory of residues for skew rational functions*](https://jep.centre-mersenne.org/item/10.5802/jep.169.pdf), *Journal de l’École polytechnique — Mathématiques* **8** (2021), 1159–1192, §1, equations (3)–(4) and the notation following them, p. 1161; §1.2, Theorem 1.2.1, p. 1163, for the tensor product over the center.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the ring structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Basic.lean#L403 "Algebra.TensorProduct.instRing"), [multiplication on pure tensors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Basic.lean#L101 "Algebra.TensorProduct.tmul_mul_tmul") and [the map from the second factor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Basic.lean#L272 "Algebra.TensorProduct.includeRight").
