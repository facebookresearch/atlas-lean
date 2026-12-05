# The tensor product of commutative cochain algebras

For nonnegative commutative rational cochain algebras $A,B$, their tensor product $A\otimes B$ has total grading and the balanced tensor cochain complex underneath. On homogeneous tensors its product and differential are

$$
(a\otimes b)(a'\otimes b')=(-1)^{|b||a'|}aa'\otimes bb',\qquad
d(a\otimes b)=da\otimes b+(-1)^{|a|}a\otimes db.
$$

The unit is $1\otimes1$. The two factor inclusions are cochain-algebra maps, and a pair of cochain-algebra maps $A\to E$, $B\to E$ gives the unique map $A\otimes B\to E$ sending $a\otimes b$ to the product of their images.

The same total direct-sum construction, signed equations and mapping property apply to integer-graded commutative cochain algebras. Every total element still has finite support; nonnegative concentration is not needed for the tensor identities.

## Proof sketch

The balanced tensor complex supplies the total differential and its square-zero equation. The signed product respects the balancing relations. Reordering the middle two factors checks associativity and graded commutativity; the same sign rule verifies the graded Leibniz equation. The factor images graded commute in $E$, so multiplication of their images respects the displayed product and differential. Pure tensors span the total complex, which proves uniqueness.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)

- [Nonnegative commutative cochain algebras](../algebra-and-generators/nonnegative-commutative-cochain-algebra.md)
- [The balanced tensor complex over an arbitrary ring](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/balanced-tensor-complex.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §2, contractible tensor factors, Theorem 2.2/Proposition 2.3 pp282–283; §4, tensor presentations of algebraic fibrations pp285–286.
