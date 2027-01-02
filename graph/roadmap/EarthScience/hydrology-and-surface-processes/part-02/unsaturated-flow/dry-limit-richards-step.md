# Dry-limit regularization of a Richards step

How should the [column balance](clm5-richards-interior-equations.md) advance
soil water if the stored liquid content is too low for the
[restricted CLM5 flux](clm5-linearized-soil-water-flux.md)?
The two limits concern different quantities: the liquid fraction relative to
porosity has a lower bound of $0.01$, and the matric potential has a lower
bound of $-10^8\,\mathrm{mm}$ (7.53). The separate storage adjustment in
§7.5 uses a water depth of $0.01\,\mathrm{mm}$.

## Depends on

- [Linearized CLM5 soil water flux on admissible inputs](clm5-linearized-soil-water-flux.md)
- [Tridiagonal form of the interior Richards balance](clm5-richards-interior-equations.md)

## Proof depends on

- [Liquid contents satisfying both hydraulic bounds](liquid-contents-satisfying-both-hydraulic-bounds.md), to identify when the stored state lies outside the hydraulic domain.
- [Unique solvability of the affine Richards column balance](unique-solvability-of-the-affine-column.md), for a sufficient step-size condition once the flux coefficients are fixed.

## Expansion

Check which choices the CLM5 technical description actually specifies in §§7.3.1–7.3.2
and 7.5. A lower bound on admissible inputs does not determine a dry-state extension,
and solvability for fixed coefficients does not select those coefficients.

Specify a regularized column step from a fixed source that treats both
limits. Distinguish the stored liquid content from the arguments of the
retention and conductivity laws. Give the interface averages, flux
coefficients and storage update when either bound is active, including
equality. Identify whether the scheme prescribes slopes or differentiates
the regularized laws. State a sourced discrete evolution result with its
initial and boundary data, not just a range bound.

## Sources

- D. Lawrence et al., *Technical Description of version 5.0 of the Community Land Model (CLM)*, NCAR, February 2018, CLM5 Documentation PDF dated 23 March 2020. Bounds and flux formulas: §§7.3.1–7.3.2, pp. 83–89, (7.47)–(7.48), (7.53), (7.66), (7.78)–(7.88), (7.104). Storage adjustment: §7.5, p. 90, paragraph after (7.110).
