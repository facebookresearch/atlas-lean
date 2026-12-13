# Source ambiguity in an EEG or MEG lead field

A lead field is a forward model: each column gives the sensor pattern produced by a unit source component at a specified location and orientation. Combining measurements from many sensors need not identify the underlying sources.

For fixed head geometry, sensor references and source basis, write $y=Lq+e$, where $L\in\mathbb R^{m\times p}$, $q\in\mathbb R^p$ contains source amplitudes, $y\in\mathbb R^m$ contains measurements at one time, and $e$ is additive error. In the unrestricted noiseless model, if $Lq_0=y$, the sources compatible with $y$ are exactly $q_0+\ker L$. In particular $p>m$ implies nonuniqueness. The conclusion concerns unrestricted amplitudes; imposing a source prior or constraint changes the inference problem.

**Example.** For one sensor with lead field $(1,2)$, the sources $(2,0)$ and $(0,1)$ are indistinguishable. Their difference lies in the kernel. A reconstruction procedure choosing one of them has used something beyond that sensor reading.

Compare [estimable fMRI contrasts](fmri-design-and-contrasts.md), where the null direction lies in the experimental design rather than in the source-to-sensor map.

## Depends on

None.

## Proof depends on

- [Rank–nullity for a linear map](../../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md) gives a nonzero kernel when there are more free source components than sensors.

## Sources

- R. Timms, [*M/EEG Source Analysis (in a Bayesian Flavour)*](https://www.fil.ion.ucl.ac.uk/spm/course/slides22-meeg/10_MEEG_source_analysis.pdf), “Problem statement,” “Formulation,” and “The lead field matrix.” The ambiguity calculation is for the stated linear measurement equation without sensor noise.
