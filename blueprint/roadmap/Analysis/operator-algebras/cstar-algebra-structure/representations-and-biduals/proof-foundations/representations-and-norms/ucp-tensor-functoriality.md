# UCP maps tensor through both C*-completions

For unital complex C*-algebras A,B,C and a UCP map phi:A→B, phi⊗id_C extends to a UCP map on both the spatial and maximal C*-tensor products, with norm at most1.

## Proof sketch

Spatial tensoring is Stinespring compression tensored with the independent C representation. For the maximal product represent B⊗maxC faithfully, dilate phi, and lift the commuting C action to the Stinespring dense span by rho(c)(sum_j pi(a_j)Vxi_j)=sum_j pi(a_j)V(c xi_j). Positivity of the Gram matrix and its commutation with c give ||rho(c)||≤||c||. This action commutes with pi(A) and intertwines V, so compression of pi·rho gives the tensor map. It is UCP and therefore contractive at every matrix level.

## Depends on

- [Spatial C*-tensor products](../../../../operator-k-theory/tensor-products-and-nuclearity/spatial-cstar-tensor-product.md)
- [Maximal C*-tensor products](../../../../operator-k-theory/tensor-products-and-nuclearity/maximal-cstar-tensor-product.md)
- [Unital completely positive maps](../../../../similarity-and-representation-problems/operator-spaces-and-von-neumann-algebras/operator-systems/matrix-order-and-positive-maps/unital-completely-positive-map.md)

## Proof depends on

- [Stinespring dilation theorem](../../../../stinespring-dilation.md)
- [Unital complete contractions are completely positive](unital-complete-contraction-positive.md)

## Sources

- Narutaka Ozawa, About the QWEP conjecture, International Journal of Mathematics15(2004),501–530, DOI10.1142/S0129167X04002417; arXiv:math/0306067v2 — [source edition](https://arxiv.org/pdf/math/0306067v2), Corollary2.4 and full commuting-action lifting proof, author p.4.
