# Unsaturated flow

In CLM5's vertical Richards step, each linearized interface flux uses the two
adjoining layers. The balance in an interior layer therefore couples its
liquid-content increment to those immediately above and below it. The flux
formulas here apply only to inputs that already satisfy the hydraulic bounds.
Extending the step to drier states is a separate problem.

- [Linearized CLM5 soil water flux on admissible inputs](clm5-linearized-soil-water-flux.md)
- [Tridiagonal form of the interior Richards balance](clm5-richards-interior-equations.md)
- [Liquid contents satisfying both hydraulic bounds](liquid-contents-satisfying-both-hydraulic-bounds.md)
- [Unique solvability of the affine Richards column balance](unique-solvability-of-the-affine-column.md)
- [Dry-limit regularization of a Richards step](dry-limit-richards-step.md)

## Related topics

For the hydraulic head convention, see [Darcy's law](../../../../Physics/fluid-mechanics/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)
under [Flow in porous media](../../../../Physics/fluid-mechanics/flow-in-porous-media/README.md).
[Van Genuchten effective saturation](../van-genuchten-water-retention-curve/van-genuchten-se.md)
is an alternative retention model, not the power law used in this step.

## Sources

- D. Lawrence et al., [*Technical Description of version 5.0 of the Community Land Model (CLM)*](https://www.cesm.ucar.edu/models/cesm2/land/CLM50_Tech_Note.pdf), NCAR, February 2018, CLM5 Documentation PDF dated 23 March 2020, §§7.3–7.3.2, pp. 82–88, (7.41)–(7.47), (7.53), (7.66), (7.71)–(7.79), (7.94)–(7.97).
- M. Th. van Genuchten, [*A closed-form equation for predicting the hydraulic conductivity of unsaturated soils*](https://www.ars.usda.gov/ARSUserFiles/20360500/pdf_pubs/P0682.pdf), *Soil Science Society of America Journal* 44 (1980), 892–898, pp. 892–893, equations [2]–[3] and [7]–[9].
