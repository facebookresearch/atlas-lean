# Descent of a polarization of a tensor product to a product with the dual

Let $S$, $A$, $A^t$, $g$ and $\varphi$ of degree $d^2$ be as in [Polarizations of the tensor product of an abelian scheme with a lattice](polarizations-of-tensor-products-with-a-lattice.md), and $K = \operatorname{Ker} \varphi$. Let $M = M_1 \oplus M_2$ with $M_1$ and $M_2$ free $\mathbb{Z}$-modules of rank $r$, and $B$ a symmetric positive definite bilinear form on $M$ whose restriction to $\{0\} \times M_2$ is divisible by $d$. Identify $A \otimes M$ with $(A \otimes M_1) \times (A \otimes M_2)$ and put $K' = \{0\} \times (K \otimes M_2)$. Then the [polarization](../rigidity-line-bundles-and-duality/polarization.md) $\varphi \otimes B$ descends along $K'$ to a polarization $\psi$ of

$$(A \otimes M_1) \times (A \otimes M_2)/(K \otimes M_2) \cong (A \otimes M_1) \times (A^t \otimes M_2) \cong (A \times_S A^t)^r$$

of degree $(\det B)^{2g}$.

## Depends on

- [Polarizations of the tensor product of an abelian scheme with a lattice](polarizations-of-tensor-products-with-a-lattice.md)
- [Dual abelian scheme](dual-abelian-scheme.md)
- [Group schemes over a base](../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)

## Proof depends on

- [Polarizations of the tensor product of an abelian scheme with a lattice](polarizations-of-tensor-products-with-a-lattice.md)

## Expansion

- Define the alternating form $e^{\xi} \colon \operatorname{Ker} \xi \times \operatorname{Ker} \xi \to \mathbb{G}_m$ attached to a polarization $\xi$ of an abelian scheme (used without definition in Moret-Bailly, *Pinceaux de variétés abéliennes*, IX, 1.4, p. 206).
- Define the subgroup schemes of $\operatorname{Ker} \xi$ isotropic for $e^{\xi}$ (used without definition in Moret-Bailly, *Pinceaux de variétés abéliennes*, IX, 1.4, p. 206).
- Prove that the forms $e^{\xi}$ are functorial for the natural injection $A \otimes M_2 \hookrightarrow A \otimes M$ and the polarization $\varphi \otimes B$ restricted to $A \otimes M_2$ (stated without proof in Moret-Bailly, *Pinceaux de variétés abéliennes*, IX, 1.5, p. 207).
- Prove that a polarization $\xi$ of an abelian scheme $C$ over $S$ descends along a finite [flat](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md) [subgroup scheme](../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md) $H \subseteq \operatorname{Ker} \xi$ isotropic for $e^{\xi}$ to a polarization of $C/H$ of degree $\deg \xi / (\operatorname{rk} H)^2$ (stated without proof in Moret-Bailly, *Pinceaux de variétés abéliennes*, IX, 1.5, p. 207).
- Prove that a polarization $\varphi \colon A \to A^t$ of an abelian scheme induces an isomorphism $A / \operatorname{Ker} \varphi \cong A^t$ (stated without proof in Moret-Bailly, *Pinceaux de variétés abéliennes*, IX, 1.5, p. 207).
- Prove that for an abelian scheme $A$ and a free $\mathbb{Z}$-module $M$ of rank $r$, the abelian scheme $A \otimes M$ is isomorphic to $A^r$ (stated without proof in Moret-Bailly, *Pinceaux de variétés abéliennes*, IX, 1.2, p. 206).

## Sources

- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129, 1985, <https://www.numdam.org/item/AST_1985__129__1_0/>: Chapter IX, 1.4–1.5, pp. 206–207.
