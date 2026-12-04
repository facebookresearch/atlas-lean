# The free graded module on degree-labelled generators

Let $R$ be a commutative ring, $B_*$ a unital associative $\mathbb Z$-graded $R$-algebra, $I$ any small set and $s:I\to\mathbb Z$ a degree function. Define the free graded left module by

$$
F(I,s)_d=\bigoplus_{i\in I} B_{d-s(i)}.
$$

Homogeneous multiplication acts on each coefficient on the left. The generator $e_i$ in degree $s(i)$ has coefficient $1\in B_0$ in position $i$ and zero elsewhere. Here $(\Sigma^sB)_d=B_{d-s}$; with this convention the underlying total module is $\bigoplus_i\Sigma^{s(i)}B_*$. Empty and infinite generator families are allowed; $B_*$ need not be graded commutative.

## Proof sketch

Each component is the direct sum of the indicated coefficient modules. Multiplication sends a finite coefficient family in degree $d$ to a finite family in degree $r+d$, using $r+(d-s(i))=(r+d)-s(i)$. The total-module comparison reorders finite support over the pairs $(d,i)$ via the bijection $(d,i)\mapsto(i,d-s(i))$. The algebra unit, associativity and bilinearity give the homogeneous module laws componentwise. The native total-module assembly applies to this graded action. Every element is a finite sum of homogeneous coefficient multiples of the displayed generators, including the zero sum for the empty family.

## Depends on

- [graded ring over commutative base](../graded-ring-over-commutative-base.md)
- [graded module over commutative base](../graded-module-over-commutative-base.md)

## Proof depends on

- [Native homogeneous graded-action record](../../graded-modules/native-external-graded-module-assembly/graded-action-record.md)
- [direct sum module instance](../../graded-modules/native-external-graded-module-assembly/direct-sum-module-instance.md)

## Sources

- Tobias Barthel and Martin Frankland, *Completed power operations for Morava E-theory*, Algebraic & Geometric Topology 15 (2015), 2065–2131 — [published edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary 4.2 and its proof, pp. 2085–2086, uses the reflexive free presentation for arbitrary graded coefficient modules. The complete generic construction and universal-property argument on this page are the explicit algebraic derivation of that input, rather than a claim that the paper prints this broader statement.
- The mathlib Community — [fixed graded-action implementation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/GradedModule.lean), DirectSum.Gmodule and its total-module construction; [fixed finite-support evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean), linearCombination and linearCombination_id_surjective. These native inputs do not alone implement the degree-labelled construction stated here.
