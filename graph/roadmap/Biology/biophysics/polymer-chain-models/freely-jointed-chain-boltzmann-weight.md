# Boltzmann weight of a freely jointed chain

A freely jointed chain in three dimensions has $n \ge 1$ independent segments of length $l > 0$ and no internal interaction energy. A configuration consists of the segment directions $u_1,\ldots,u_n$ on the unit sphere $S^2$. Fix a unit vector $e$ along the axis of a constant end force of magnitude $f \ge 0$, and let $\theta_i$ be the angle between $u_i$ and $e$.

At temperature $T > 0$, with Boltzmann constant $k_B > 0$, the **unnormalized Boltzmann weight** of the configuration relative to the product of the surface-area measures on the spheres is

$$
w_f(u_1,\ldots,u_n) = \exp\!\left(\frac{f l}{k_B T}\sum_{i=1}^n \cos\theta_i\right).
$$

## Depends on

- [Unit sphere in three dimensions](../freely-jointed-chain/sphere.md)
- [Surface-area measure on the sphere](../freely-jointed-chain/sigma.md)

## Proof depends on

None.

## Sources

- A. Tokmakoff, *Concepts in Biophysical Chemistry*, Chemistry LibreTexts, §9.3, page ID 294314, revision 9 (page dated 2 September 2021), derivation for the freely jointed chain: the projection of the end force onto the segment vectors and the angular integral for independent segments. <https://chem.libretexts.org/Bookshelves/Biological_Chemistry/Concepts_in_Biophysical_Chemistry_(Tokmakoff)/02:_Macromolecules/09:_Macromolecular_Mechanics/9.03:_Polymer_Elasticity_and_ForceExtension_Behavior>
- ATLAS, [configuration integral](../freely-jointed-chain/partition-function.md), `WantedExt.Biology.Biophysics.FreelyJointedChainWanted.partitionFunction` in module `Domains.Biology.Biophysics.FreelyJointedChainPartitionFunctionAndMeanExtension`, for the integrand on the product of spheres, including at zero force.
