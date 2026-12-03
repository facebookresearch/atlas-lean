# The operator associated to a projective tensor

For Banach spaces X,Y over the same K=R or C, the canonical map $Phi_{X,Y}:X*$ completed-projective-tensor Y→L(X,Y) sends f tensor y to(x↦f(x)y). It has norm at most1. On any summable representation u=sum_j f_j tensor y_j, $Phi_{X,Y}(u)(x)=sum_j f_j(x)y_j$. Write $Phi_E=Phi_{E,E}$ for its self-space specialization.

## Construction

The rank-one bilinear map X*×Y→L(X,Y) has norm at most1. Every algebraic projective decomposition therefore bounds the induced operator norm. Since Y is complete, L(X,Y) is Banach; extend the bounded algebraic map to the completed projective tensor. This proves representation independence and the summable-series formula for arbitrary domain and target spaces.

## Depends on

- [Projective tensor products of Banach spaces](../../../tensor-products/banach-projective-tensor-product.md)
- [Absolutely summable projective-tensor series](projective-tensor-series-representation.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica147 (1981),89–108 — [source edition](https://doi.org/10.1007/BF02392870), Printed p90 formula(0.1) and pp91–92 trace criterion.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Banach.lean), completeness of bounded operators.
