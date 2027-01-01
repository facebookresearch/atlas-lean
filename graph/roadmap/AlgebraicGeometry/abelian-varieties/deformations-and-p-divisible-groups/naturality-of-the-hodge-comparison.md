# Naturality of the Hodge comparison for abelian schemes

Let $p$ be a prime, $R$ a commutative ring in which $p$ is nilpotent and $R_0 = R/I$, where
$I$ is a nilpotent ideal with nilpotent divided powers. For an abelian scheme $A$ over $R$ put
$A_0 = A \times_R R_0$ and $X = A[p^\infty]$. Use the canonical identification of the reduction
of $X$ with $A_0[p^\infty]$ in the comparison

$$
c_A \colon \mathbb D(A_0[p^\infty])_R \xrightarrow{\sim} H_1^{\mathrm{dR}}(A/R).
$$

Here $\mathbb D$ is the covariant Dieudonné crystal, $H_1^{\mathrm{dR}}(A/R)$ is the dual of
first de Rham cohomology, and $\operatorname{Lie}$ denotes the tangent module at the identity.
Write $A^t$ for the dual abelian scheme, $X^t$ for the Serre dual and $(-)^\vee$ for the
$R$-linear dual. The comparison takes the
submodule $\operatorname{Lie}(X^t/R)^\vee$ onto $\operatorname{Lie}(A^t/R)^\vee$, the annihilator
of the invariant differentials $\omega_A \subset H^1_{\mathrm{dR}}(A/R)$, and identifies the
quotient $\operatorname{Lie}(X/R)$ with $\operatorname{Lie}(A/R)$.

For a homomorphism $f \colon A \to B$ over $R$, write $f_0$ for its reduction and $f^t$ for
its dual. The comparison intertwines the map of crystals induced by $f_0[p^\infty]$ with the
dual of de Rham pullback:

$$
c_B \circ \mathbb D(f_0[p^\infty])_R = (f^*)^\vee \circ c_A.
$$

On the Hodge submodules the map from $A$ to $B$ is $\operatorname{Lie}(f^t)^\vee$ and on the
quotients it is $\operatorname{Lie}(f)$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Dual abelian scheme](../abelian-schemes/dual-abelian-scheme.md), for $A^t$ and $f^t$
- [p-divisible group](p-divisible-group.md), for $X$, its Serre dual and the maps on $p$-power torsion
- [De Rham cohomology of abelian schemes](de-rham-cohomology-of-abelian-schemes.md), for the dual Hodge sequences
- [Grothendieck–Messing deformation theorem](grothendieck-messing-theorem.md), for divided powers, the crystal and $c_A$

## Proof depends on

- [Grothendieck–Messing deformation theorem](grothendieck-messing-theorem.md), items 2–3, for functoriality of the exact sequence and its comparison with de Rham homology
- [De Rham cohomology of abelian schemes](de-rham-cohomology-of-abelian-schemes.md), item 2, for the annihilator description

## Sources

- C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups: Density of Hecke
  orbits, and a conjecture by Grothendieck*, Göttingen lecture notes,
  [arXiv:math/0701479v1](https://arxiv.org/abs/math/0701479v1) (2007), (1.18) and (1.20),
  pp. 7–8, Theorem 2.4 (i)–(iii), p. 14, (2.6), p. 15, and (2.10), p. 16 (the natural
  comparison of exact sequences and the convention for the crystal of an abelian scheme).
- T. J. Haines, *Introduction to Shimura varieties with bad reduction of parahoric type*, survey,
  [arXiv:math/0409482v1](https://arxiv.org/abs/math/0409482v1) (2004), p. 22 and §14.1, p. 57
  (covariance and the two dual Hodge filtrations).
