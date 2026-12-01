# Control overlap identifies relative measurement efficiencies

Consider a finite nonempty set of taxa $I$ and calibration samples with known, nonempty supports $S_c\subseteq I$. Every taxon occurs in at least one control. Within each support the true abundances $a_i^c$ are known up to a common factor, are positive, and give observed shares $o_i^c$ by the [multiplicative model](multiplicative-measurement.md), with a single positive efficiency vector $b$ across controls. Assume the observations satisfy that model exactly.

Join distinct taxa when they occur in the same control. The compatible efficiency vectors are precisely the vectors obtained from $b$ by multiplying by an arbitrary positive constant on each connected component. In particular **all relative efficiencies are identifiable if and only if the overlap graph is connected**. No control has to contain all taxa.

For co-occurring $i,j$, the ratio $(o_i^c/o_j^c)/(a_i^c/a_j^c)$ fixes $b_i/b_j$. Multiplying these ratios along a path fixes any within-component ratio. Conversely each control lies wholly in one component, so rescaling all efficiencies on that component leaves every observed share unchanged. This is identifiability in the exact model, not a precision guarantee for noisy controls.

## Depends on

- [Multiplicative measurement of a community composition](multiplicative-measurement.md)

## Proof depends on

- [Multiplicative measurement of a community composition](multiplicative-measurement.md)

## Sources

- M. R. McLaren, A. D. Willis and B. J. Callahan, “Consistent and correctable bias in metagenomic sequencing experiments,” *eLife* 8 (2019), e46923, Appendix 2, “Bias estimation from controls with different taxon compositions,” connectivity criterion; Results, equation (3) for within-control ratios. [Journal article](https://doi.org/10.7554/eLife.46923).
