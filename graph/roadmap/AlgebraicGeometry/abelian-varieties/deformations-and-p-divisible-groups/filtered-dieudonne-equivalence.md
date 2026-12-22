# The filtered Dieudonné equivalence for abelian schemes

Let $p$ be a prime and $R$ a commutative ring in which $p$ is nilpotent. Let $I \subset R$
be a nilpotent ideal equipped with nilpotent divided powers and put $R_0 = R/I$.
For an abelian scheme $A_0$ over $R_0$, write $C(A_0)$ for the value of its first crystalline
cohomology crystal on the thickening $\operatorname{Spec} R_0 \hookrightarrow \operatorname{Spec} R$.
We use the contravariant convention: a homomorphism $f_0 \colon A_0 \to B_0$ gives a map
$C(f_0) \colon C(B_0) \to C(A_0)$.

The reduction of $C(A_0)$ is canonically $H^1_{\mathrm{dR}}(A_0/R_0)$. For each lift $A$ of
$A_0$ to $R$, the comparison identifies $H^1_{\mathrm{dR}}(A/R)$ with $C(A_0)$. Under this
identification the Hodge submodule $\omega_A$ of invariant differentials is locally a direct
summand and reduces to $\omega_{A_0}$.

Consider the category with the following objects and arrows:

- An object is a pair $(A_0,F)$ with $A_0$ as above and $F \subset C(A_0)$ a locally direct
  summand such that $F \otimes_R R_0 = \omega_{A_0}$ inside $H^1_{\mathrm{dR}}(A_0/R_0)$.
- An arrow $(A_0,F) \to (B_0,G)$ is a homomorphism $f_0 \colon A_0 \to B_0$ over $R_0$ for
  which $C(f_0)(G) \subseteq F$.

The functor from abelian schemes over $R$ to this category that sends $A$ to
$(A \times_R R_0,\omega_A)$ and homomorphisms to their reductions is an equivalence.
For fixed $A_0$, every such $F$ occurs as $\omega_A$ for a lift $A$ equipped with an
identification $A \times_R R_0 \cong A_0$. Full faithfulness means that for any two abelian
schemes $A,B$ over $R$, reduction gives a bijection

$$
\operatorname{Hom}_R(A,B) \xrightarrow{\sim}
\{ f_0 \in \operatorname{Hom}_{R_0}(A_0,B_0) : C(f_0)(\omega_B) \subseteq \omega_A \},
$$

where $A_0$ and $B_0$ are the reductions of $A$ and $B$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Grothendieck–Messing deformation theorem](grothendieck-messing-theorem.md), for nilpotent divided powers
- [De Rham cohomology of abelian schemes](de-rham-cohomology-of-abelian-schemes.md), for the Hodge submodule
- [Crystalline nature of the de Rham cohomology of abelian schemes](crystalline-nature-of-the-de-rham-cohomology-of-abelian-schemes.md), for first crystalline cohomology and the comparison for a lift

## Proof depends on

- [Serre–Tate theorem](serre-tate-theorem.md), for passage to the $p$-divisible group over the affine thickening
- [Grothendieck–Messing deformation theorem](grothendieck-messing-theorem.md), item 4, for lifts of $p$-divisible groups and their homomorphisms
- [Naturality of the Hodge comparison for abelian schemes](naturality-of-the-hodge-comparison.md), for compatibility with homomorphisms of lifts

## Sources

- A. J. de Jong, *The moduli spaces of principally polarized abelian varieties with
  $\Gamma_0(p)$-level structure*, Journal of Algebraic Geometry 2 (1993), 667–688,
  [author's DVI](https://www.math.columbia.edu/~dejong/papers/SGEE.dvi) (5 October 1998),
  §2, p. 7, definition of the contravariant crystal and Theorem 2.1 (the equivalence with
  filtered pairs); §4, proof of Proposition 4.5, p. 16 (the condition on maps).
- A. Genestier and B. C. Ngô, [*Lectures on Shimura varieties*](https://math.uchicago.edu/~ngo/Shimura.pdf),
  IHÉS summer school, 2006 (PDF dated 18 December 2008), §2.5, pp. 17–18, setup and
  Theorem 2.5.1 (comparison, reduction of the Hodge submodule and the equivalence for fixed $A_0$).
- C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups: Density of Hecke
  orbits, and a conjecture by Grothendieck*, Göttingen lecture notes,
  [arXiv:math/0701479v1](https://arxiv.org/abs/math/0701479v1) (2007), §2, introduction (2)–(3),
  p. 11, Theorem 2.4 (iii)–(iv), pp. 14–15, and (2.6)–(2.7), p. 15 (the $p$-divisible group
  description; their Serre–Tate statement assumes a coherent ideal sheaf).
