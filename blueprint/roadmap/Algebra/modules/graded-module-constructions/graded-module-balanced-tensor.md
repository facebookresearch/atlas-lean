# The balanced tensor of graded modules

For a graded-commutative $R$-algebra $B_*$ and graded left $B_*$-modules $M_*,N_*$, define the degree-$d$ balanced tensor by taking $\bigoplus_{a+b=d}M_a\otimes_RN_b$ and imposing the homogeneous relations

$$
(m\cdot r)\otimes n=m\otimes(rn),\qquad m\cdot r=(-1)^{a i}rm
$$

for $m\in M_a$, $r\in B_i$, with the index of $n$ chosen so the total degree is $d$. This gives a graded $B_*$-module with the universal property for degree-preserving balanced bilinear maps. Associativity and unit are induced by those of tensor products and the action. Its Koszul symmetry sends $m\otimes n$ to $(-1)^{ab}n\otimes m$ for $n\in N_b$.

## Depends on

- [Full graded module datum](graded-module-over-commutative-base.md)
- [Module additive tensor category](../../categories-of-algebraic-structures/modules/ordinary-module-tensor-category/module-category-additive-tensor.md)

## Sources

- C. Rezk, *The congruence criterion for power operations in Morava E-theory*, Homology, Homotopy and Applications 11(2) (2009), 327–379 — [published edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Examples 2.4 and §2.6, p. 333. The stated construction makes explicit this settled graded-module datum and its comparison.
