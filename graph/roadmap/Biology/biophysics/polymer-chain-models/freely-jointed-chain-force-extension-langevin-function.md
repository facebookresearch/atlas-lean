# Force–extension of the freely jointed chain

A three-dimensional freely jointed chain consists of $n \ge 1$ independent segments of length $l > 0$ with directions on the unit sphere and no interaction energy. Apply a constant force $f \ge 0$ to one end along a fixed axis at temperature $T > 0$. Write $k_B > 0$ for Boltzmann's constant and $\varphi = f l/(k_B T)$ for the dimensionless force. A segment making an angle $\theta$ with the axis has direction density proportional to $e^{\varphi\cos\theta}$ with respect to surface area $d\Omega$ on $S^2$.

The one-segment partition function is

$$
z(\varphi) = \int_{S^2} e^{\varphi\cos\theta}\,d\Omega = 4\pi\frac{\sinh\varphi}{\varphi} \quad (\varphi > 0), \qquad z(0) = 4\pi.
$$

Let $x = l\sum_{i=1}^n \cos\theta_i$ be the end-to-end displacement along the axis, where $\theta_i$ is the angle for segment $i$. Its mean is

$$
E[x] = n l\, \mathcal{L}(\varphi), \qquad \mathcal{L}(\varphi) = \coth\varphi - \frac1\varphi \ (\varphi > 0), \quad \mathcal{L}(0) = 0,
$$

where $\mathcal{L}$ is the Langevin function extended continuously at $0$. For $\varphi \to 0$, $E[x] = n l^2 f/(3 k_B T) + O(\varphi^3)$, a linear entropic spring with constant $3 k_B T/(n l^2)$; for $\varphi \to \infty$, $E[x] = n l\,(1 - 1/\varphi) + O(e^{-2\varphi})$.

## Depends on

- [Unit sphere in three dimensions](../freely-jointed-chain/sphere.md)
- [Surface-area measure on the sphere](../freely-jointed-chain/sigma.md)
- [Boltzmann weight of a freely jointed chain](freely-jointed-chain-boltzmann-weight.md)
- [Partition function of the chain](../freely-jointed-chain/partition-function.md)
- [Mean extension along the force](../freely-jointed-chain/mean-extension.md)
- [Hyperbolic sine quotient with its value at zero](../freely-jointed-chain/sinhc.md)
- [Langevin function](../freely-jointed-chain/langevin.md)

## Proof depends on

- [Single-segment partition function](../freely-jointed-chain/integral-exp-inner.md)
- [Partition function and Langevin force–extension law](../freely-jointed-chain/partition-function-and-mean-extension.md)
- [Orientation polarization of polar molecules](../../../Physics/fields-electromagnetism/dielectrics/orientation-polarization-of-polar-molecules.md) — analyticity and cubic remainder of the Langevin function
- [Weak- and strong-force limits](../freely-jointed-chain/langevin-asymptotics.md) — weak-force extension and inverse spring law

## Expansion

Keep $n,l,k_B,T$ fixed as the force varies. At weak force, relate the cubic error in the scalar Langevin function to the error in the mean extension. At strong force, supply a source or proof for the $O(e^{-2\varphi})$ remainder in the mean extension. The [weak- and strong-force limits](../freely-jointed-chain/langevin-asymptotics.md) ask only for an $o(1/\varphi)$ remainder in the Langevin function at infinity. Tokmakoff gives the leading strong-force approximation without an error bound.

## Sources

- A. Tokmakoff, *Concepts in Biophysical Chemistry*, Chemistry LibreTexts, §9.3, Polymer Elasticity and Force–Extension Behavior, page ID 294314, revision 9 (page dated 2 September 2021), Force/Extension Behavior for a Freely Jointed Chain, Eqs. (9.3.5)–(9.3.7) and the weak- and strong-force limits in the derivation. <https://chem.libretexts.org/Bookshelves/Biological_Chemistry/Concepts_in_Biophysical_Chemistry_(Tokmakoff)/02:_Macromolecules/09:_Macromolecular_Mechanics/9.03:_Polymer_Elasticity_and_ForceExtension_Behavior> This section gives the force–extension formula and leading terms, not the two error bounds. It prints $2\pi\sinh\varphi/\varphi$ per segment but gives the same mean extension.
- ATLAS, [Single-segment partition function](../freely-jointed-chain/integral-exp-inner.md), `WantedExt.Biology.Biophysics.FreelyJointedChainWanted.integral_exp_inner` in module `Domains.Biology.Biophysics.FreelyJointedChainIntegralExpInner`, for the single-segment integral with the full surface-area factor $4\pi$.
- ATLAS, [Partition function and Langevin force–extension law](../freely-jointed-chain/partition-function-and-mean-extension.md), `WantedExt.Biology.Biophysics.FreelyJointedChainWanted.partitionFunction_and_meanExtension` in module `Domains.Biology.Biophysics.FreelyJointedChainPartitionFunctionAndMeanExtension`, for the product over segments and the mean extension as $k_B T$ times the force derivative of the log partition function, including at zero force.
- ATLAS, [Orientation polarization of polar molecules](../../../Physics/fields-electromagnetism/dielectrics/orientation-polarization-of-polar-molecules.md), `MathlibExt.Physics.langevin_orientation_polarization` in module `MathlibExt.Physics.LangevinOrientationPolarization`, second conjunct, for analyticity and the cubic error in the scalar Langevin function at zero.
- Original model: W. Kuhn and F. Grün, [Beziehungen zwischen elastischen Konstanten und Dehnungsdoppelbrechung hochelastischer Stoffe](https://doi.org/10.1007/bf01793684), *Kolloid-Zeitschrift* 101(3) (1942), 248–271 (not read; unverified).
