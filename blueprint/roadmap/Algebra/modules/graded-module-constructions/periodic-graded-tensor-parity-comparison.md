# Periodic graded tensor becomes the omega-twisted parity tensor

Under restriction to degrees $0,-1$, the balanced graded tensor of periodic modules corresponds to the $\omega$-twisted tensor of their parity pairs:

$$
(M\otimes_BN)_0\cong(M_0\otimes_RN_0)\oplus(M_{-1}\otimes_RN_{-1}\otimes_R\omega),
$$


$$
(M\otimes_BN)_{-1}\cong(M_0\otimes_RN_{-1})\oplus(M_{-1}\otimes_RN_0).
$$

The odd-odd symmetry on the first line is minus the ordinary factor interchange; the two mixed summands on the second line are interchanged by the ordinary symmetry.

## Proof sketch

Reduce each homogeneous tensor using the invertible even component shifts and the balanced relations. The two possibilities for parity give the displayed summands. Two degree-minus-one representatives have combined degree minus two, so moving them to degree zero contributes one factor of $\omega$. The universal property of the balanced tensor gives the inverse comparison; the Koszul sign on two odd representatives is minus one. Associativity and unit comparisons agree because they arise from the same balanced products and coherent line powers.

## Depends on

- [Balanced graded tensor](graded-module-balanced-tensor.md)
- [Periodic reconstruction](periodic-graded-module-reconstruction.md)
- [Omega-twisted tensor](../../../CategoryTheory/monoidal-categories/twisted-graded-tensor-categories/omega-twisted-tensor-product.md)

## Proof depends on

- [Component-shift isomorphisms](periodic-graded-component-shift.md)

## Sources

- C. Rezk, *The congruence criterion for power operations in Morava E-theory*, Homology, Homotopy and Applications 11(2) (2009), 327–379 — [published edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Examples 2.4 and §2.6, p. 333. The stated construction makes explicit this settled graded-module datum and its comparison.
