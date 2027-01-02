# Terzaghi consolidation

Terzaghi's equation describes how excess pore pressure dissipates in a saturated layer.
The fundamental mode below uses two drained faces and the full layer thickness. The
section on general initial data covers both single and double drainage.

## The fundamental consolidation mode

- [Fundamental drained consolidation mode](consolidation-mode.md)
- [Explicit form of the consolidation mode](consolidation-mode-eq.md)
- [The consolidation mode solves the Terzaghi consolidation equation](consolidation-mode-pde.md)
- [The consolidation mode vanishes at the drained face of zero depth](consolidation-mode-zero-left.md)
- [The consolidation mode vanishes at the drained face of full depth](consolidation-mode-zero-right.md)
- [Initial sine profile of the consolidation mode](consolidation-mode-time-zero.md)
- [The consolidation mode starts at its full amplitude at mid-depth](consolidation-mode-midpoint-time-zero.md)
- [The consolidation mode never exceeds its initial amplitude](consolidation-mode-abs-le-amplitude.md)

## Depth average and settlement

- [Depth average of the consolidation mode](consolidation-mode-average.md)
- [Settlement of the consolidation mode](consolidation-mode-settlement.md)
- [Integral of the first sine mode over a layer](integral-sin-pi-mul-div.md)
- [The depth-averaged excess pore pressure of the consolidation mode](consolidation-mode-average-eq.md)
- [Settlement of the consolidation mode as an effective-stress integral](consolidation-mode-settlement-eq-effecti.md)
- [Settlement of the consolidation mode in closed form](consolidation-mode-settlement-eq.md)
- [The settlement of the consolidation mode is nonnegative](consolidation-mode-settlement-nonneg.md)

## General initial data

For drainage path $H_{\mathrm{dr}}>0$, the layer has thickness $H_{\mathrm{dr}}$ with one
face drained and $2H_{\mathrm{dr}}$ with both faces drained. A zero-flux mid-plane is valid
in the second model exactly for symmetric initial pressure. For square-integrable data,
convergence in $L^2$ at time zero is a separate requirement from uniform convergence
on strips bounded away from zero.

- [Sine expansion for a layer with one drained face](consolidation-sine-series.md)
- [Spectral solution and initial trace for consolidation](spectral-consolidation-solution.md)
- [Classical consolidation with one or two drained faces](classical-consolidation-boundaries.md)
- [Symmetry of initial pore pressure and vanishing even sine coefficients](consolidation-even-sine-coefficients-symmetry.md)
- [Zero mid-plane flux forces vanishing even sine coefficients](consolidation-mid-plane-derivative-series-zero.md)
- [Impermeable mid-plane and half-layer reflection in a doubly drained layer](consolidation-mid-plane-flux-and-reflection.md)

## Sources

- Arnold Verruijt, [*Soil Mechanics*](https://geo.verruijt.net/software/SoilMechBook2012.pdf#page=102), Delft University of Technology, 2012 screen version, §§16.1–16.2, pp. 102–103, for the drainage models and the series under uniform loading.
