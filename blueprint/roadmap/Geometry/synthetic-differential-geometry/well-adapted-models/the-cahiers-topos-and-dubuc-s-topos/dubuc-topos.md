# Dubuc's topos of germ-determined C∞-rings

Let B be the full category of finitely generated germ-determined C∞-rings,
with every C∞-homomorphism as a morphism, and let J be the open-cover topology
on Bᵒᵖ. **Dubuc's topos** is

$$
 \mathcal E_D=\operatorname{Sh}(B^{\mathrm{op}},J),
$$

the Grothendieck topos of set-valued sheaves on a small skeleton of this site.
Its manifold comparison is

$$
 i_D:\mathrm{Mf}\xrightarrow{C^\infty(-)}B^{\mathrm{op}}
               \xrightarrow{y}\mathcal E_D,
 \qquad i_D(M)=y\bigl(C^\infty(M)\bigr),
$$

where Mf consists of real smooth, Hausdorff, second-countable manifolds without
boundary. Subcanonicity makes y(A) a sheaf. The smooth line is
R_D = y(C∞(ℝ)); on the stage ℓA it has value

$$
 R_D(\ell A)=\operatorname{Hom}_{C^\infty\mathrm{Ring}}
                         (C^\infty(\mathbb R),A)\cong A.
$$

Thus R_D is the underlying-set functor on B, with pointwise smooth operations.
The site here includes all finitely generated germ-determined rings, not just
finitely presented rings or the manifold–Weil rings of the Cahiers site.

## Depends on

- [Open-cover topology](open-cover-topology.md)
- [Subcanonicity of the open-cover topology](open-cover-topology-is-subcanonical.md)
- [Rings of smooth functions are finitely presented](../c-infinity-rings/smooth-functions-on-manifolds/smooth-function-rings-are-finitely-presented.md)
- [C^n manifolds with corners](../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)
- [Grothendieck topology](../../../../CategoryTheory/sites-and-sheaves/grothendieck-topology.md)

## Proof depends on

- [Free C∞-rings](../c-infinity-rings/free-c-infinity-rings.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, §III.8, equation (8.3) and the
  surrounding definition of E and R = i(ℝ).
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
