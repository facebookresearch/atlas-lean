# AP forces projective-tensor operator injectivity

If E has AP, Phi:E* completed-projective-tensor E→L(E) is injective.

## Proof sketch

Repack a kernel tensor as sum g_j tensor y_j with summable functional norms and y_j→0. The vector support with0 is compact. AP gives a finite-rank S uniformly near identity there. Regard S as a bounded map S_F:E→F=range(S); the projective estimate ||id tensor S_F||≤||S_F|| extends it to the completions. The F-valued tensor v=(id tensor S_F)u has $Phi_{E,F}(v)=S_F$ Phi_E(u)=0, so finite-target injectivity gives v=0. Its image under the bounded tensor map induced by F→E is also0. The projective norm of u minus that image is at most(sum||g_j||)sup_j||y_j−Sy_j||, arbitrarily small. Let the error vanish.

## Depends on

- [Approximation property](../has-approximation-property.md)
- [The operator associated to a projective tensor](tensor-associated-operator.md)

## Proof depends on

- [Repacking a projective series with a null vector sequence](null-sequence-tensor-repacking.md)
- [Finite-range tensors are detected by their operators](finite-range-tensor-injectivity.md)
- [Bounded maps on completed projective tensors](bounded-projective-tensor-map.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica147 (1981),89–108 — [source edition](https://doi.org/10.1007/BF02392870), Printed pp91–92, AP and the canonical tensor map.
