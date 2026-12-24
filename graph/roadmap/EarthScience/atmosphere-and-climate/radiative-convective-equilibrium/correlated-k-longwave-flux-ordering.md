# Correlated-k quadrature and longwave flux ordering

This node concerns the passage from [transmission bins for one homogeneous path](malkmus-band-transmission-bins.md) to fluxes through a column whose layers have different absorption spectra. The target is a comparison of longwave fluxes, not just a comparison of transmissions.

## Depends on

- [Transmission-preserving bins for a Malkmus band](malkmus-band-transmission-bins.md)

## Proof depends on

None.

## Expansion

For the Malkmus construction, specify how the same cumulative-probability bins are paired across heights within each band. Separate the rank-correlation assumption from the quadrature rule. Give the layer emission terms, angular weights and boundary fluxes before summing over bands. For any monotonicity result, identify the flux component and level, the order on the input profiles and what remains fixed. Check the comparison against the emitting-layer equations rather than inferring it from path transmission.

## Sources

- A. A. Lacis and V. Oinas, [*A Description of the Correlated k Distribution Method for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in Vertically Inhomogeneous Atmospheres*](https://www.giss.nasa.gov/pubs/docs/1991/1991_Lacis_la01100t.pdf), J. Geophys. Res. 96 (1991), §3.4, p. 9038, (25)–(27) (binning); §4.1, pp. 9040–9041 (common bins and limits of the correlation assumption); Appendix A, p. 9055, (A9)–(A13) (layer intensities and fluxes).
- R. J. Hogan and M. Matricardi, [*Evaluating and improving the treatment of gases in radiation schemes: the Correlated K-Distribution Model Intercomparison Project (CKDMIP)*](https://gmd.copernicus.org/articles/13/6501/2020/gmd-13-6501-2020.pdf), Geosci. Model Dev. 13 (2020), §1, pp. 6501–6503 (spectral ranks, quadrature and longwave source terms).
