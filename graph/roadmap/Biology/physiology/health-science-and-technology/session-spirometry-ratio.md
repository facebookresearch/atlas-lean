# The reported FEV₁/FVC ratio of a spirometry session

The session ratio compares the largest eligible one-second volume with the largest eligible forced vital capacity. The two readings can come from different maneuvers. Taking the highest single-maneuver ratio answers a different question.

Work within one testing set, either before or after a bronchodilator (a medicine that widens the airways); do not combine the two sets. The quality flags for each reading are inputs, using the acceptability and usability criteria in Table 7 of the cited standard. For FEV₁, let $E$ contain all acceptable FEV₁ readings; if none is acceptable, use all usable FEV₁ readings instead. Form $C$ independently by the same rule for FVC.

**Definition.** For finite nonempty sets of readings in the same volume units and $\max C>0$, the reported ratio is

$$
R=\frac{\max E}{\max C}.
$$

It is dimensionless; $100R$ is the numerical percentage. If either quantity lacks even a usable reading, this construction has no value. With two fully acceptable maneuvers giving (FEV₁, FVC) of (2.80, 3.60) and (2.75, 3.70) L, the session ratio is $2.80/3.70$, about 0.757. It is neither the largest individual ratio nor the mean of the two ratios.

## Depends on

- [Forced expiratory volumes from a volume–time trace](forced-expiratory-volumes.md)

## Proof depends on

None; the selection and ratio are reporting conventions.

## Sources

- B. L. Graham et al., [Standardization of Spirometry 2019 Update](https://doi.org/10.1164/rccm.201908-1590ST), “Reported Values,” opening paragraph and Table 9; Table 7 gives the quality criteria.
