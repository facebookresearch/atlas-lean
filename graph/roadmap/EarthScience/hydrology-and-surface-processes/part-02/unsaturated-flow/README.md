# Unsaturated flow

CLM5 advances soil water through a vertical column
using a finite-difference scheme for Richards' equation. The retention law
sets bounds at the dry end. The water balance, not a bound on the retention
curve, determines how the liquid content changes.

- [Linearized soil water flux between layers in CLM5](clm5-linearized-soil-water-flux.md)
- [Tridiagonal interior equations for a Richards step in CLM5](clm5-richards-interior-equations.md)

## Related topics

For the hydraulic head convention, see [Darcy's law](../../../../Physics/fluid-mechanics/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)
under [Flow in porous media](../../../../Physics/fluid-mechanics/flow-in-porous-media/README.md).
[Van Genuchten effective saturation](../van-genuchten-water-retention-curve/van-genuchten-se.md)
is an alternative retention model, not the power law used in this step.

## Sources

- D. Lawrence et al., [*Technical Description of version 5.0 of the Community Land Model (CLM)*](https://www.cesm.ucar.edu/models/cesm2/land/CLM50_Tech_Note.pdf), NCAR, February 2018, CLM5 Documentation PDF dated 23 March 2020, §§7.3–7.3.2, pp. 82–88, (7.41)–(7.47), (7.53), (7.66), (7.71)–(7.79), (7.94)–(7.97).
- M. Th. van Genuchten, [*A closed-form equation for predicting the hydraulic conductivity of unsaturated soils*](https://www.ars.usda.gov/ARSUserFiles/20360500/pdf_pubs/P0682.pdf), *Soil Science Society of America Journal* 44 (1980), 892–898, pp. 892–893, equations [2]–[3] and [7]–[9].
