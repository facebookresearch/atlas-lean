# Euler multiplication identifies transfer indecomposables with restriction primitives

Let $m=p^k$ with $k\ge 1$ and $R_m=E^0B\Sigma_m$. Let $I_m$ be the sum of the transfer images from the proper partition subgroups $\Sigma_i\times\Sigma_{m-i}$, and let $J_m$ be the intersection of the kernels of restriction to those subgroups. For the complex reduced permutation representation $\bar\rho_m^{\mathbb C}$, set $c_m=e(\bar\rho_m^{\mathbb C})\in R_m$. Multiplication by $c_m$ induces an $R_m$-module isomorphism

$$
R_m/I_m\xrightarrow{\bar a\mapsto a c_m}J_m.
$$

These are respectively the weight-$m$ indecomposables for the transfer product and the weight-$m$ primitives for the block-sum coproduct on completed symmetric-group cohomology.

## Proof sketch

Restriction of the reduced permutation representation to a proper partition subgroup has a trivial line, so its Euler class restricts to zero. The projection formula gives $I_mJ_m=0$, hence multiplication by $c_m$ factors through $R_m/I_m$. In Strickland's double-suspension comparison the Thom isomorphism identifies the map with multiplication by $c_m$. Its reduction is onto the relevant residue primitives; the finite-free weight pieces lift the surjection to $E_0$ by Nakayama. The generalized character calculation gives the same rank for $R_m/I_m$ and $J_m$, namely the number of index-$m$ lattices in $\mathbb Z_p^n$. The surjection of finite free modules of equal rank is an isomorphism.

## Depends on

- [The symmetric-group cohomology transfer quotient](../additive-operation-construction/symmetric-group-transfer-quotient.md)

## Proof depends on

- [Finite freeness of the p-power transfer quotient](../additive-operation-construction/morava-e-weight-p-transfer-quotient-finite-free.md)

## Sources

- N. P. Strickland, *Morava E-theory of symmetric groups*, Topology 37(4) (1998), 757–779. — [journal edition](https://doi.org/10.1016/S0040-9383(97)00054-2); [arXiv v1](https://arxiv.org/abs/math/9801125v1), Definition 8.4 and Theorems 8.5–8.6, printed p. 12; §8 proof of the annihilator and generation assertions.
- C. Rezk, *The congruence criterion for power operations in Morava E-theory*, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [journal edition](https://doi.org/10.4310/HHA.2009.v11.n2.a16), Remark 7.4, pp. 358–359, for the homological suspension comparison obtained by duality (arXiv v2, Remark 7.5).
