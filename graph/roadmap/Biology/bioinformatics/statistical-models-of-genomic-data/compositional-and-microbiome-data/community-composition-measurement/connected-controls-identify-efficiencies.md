# Control overlap identifies relative measurement efficiencies

Consider a finite nonempty set of taxa $I$ and calibration samples with known, nonempty supports $S_c\subseteq I$. Every taxon occurs in at least one control. Within each support the true abundances $a_i^c$ are known up to a common factor, are positive, and give observed shares $o_i^c$ by the [multiplicative model](multiplicative-measurement.md), with a single positive efficiency vector $b$ across controls. Assume the observations satisfy that model exactly.

Join distinct taxa when they occur in the same control. An efficiency vector $b'$ is compatible when the multiplicative model with $b'$ and the same representatives $a^c$ reproduces every observed share $o^c$. The relative efficiencies are identifiable when every compatible $b'$ has $b'_i/b'_j = b_i/b_j$ for all $i,j$. The compatible efficiency vectors are precisely the vectors obtained from $b$ by multiplying by an arbitrary positive constant on each connected component. In particular **all relative efficiencies are identifiable if and only if the overlap graph is connected**.

For every control $c$ and all $i, j \in S_c$, $(o_i^c/o_j^c)/(a_i^c/a_j^c) = b_i/b_j$. Every compatible efficiency vector $b'$ has $b'_i/b'_j = b_i/b_j$ whenever $i$ and $j$ lie in the same connected component. Each support $S_c$ lies within a single connected component.

## Remarks

The source's claims beyond the statement above. The source estimates the bias, its vector of efficiencies defined only up to a common positive factor, from the control samples as the vector that minimizes the residual sum of squared errors. It states that this estimate is uniquely determined up to that factor, for the taxa present in at least one control sample, if and only if the taxon co-occurrence network has a single component; the network has the taxa as nodes and joins two taxa when they occur in the same sample, and each of its components is a set of taxa within which the bias can be estimated but across which it cannot (Appendix 2, “Taxonomic overlap among control samples needed for a fully-determined bias estimate”).

## Sources

- M. R. McLaren, A. D. Willis and B. J. Callahan, “Consistent and correctable bias in metagenomic sequencing experiments,” *eLife* 8 (2019), e46923, Appendix 2, “Taxonomic overlap among control samples needed for a fully-determined bias estimate,” connectivity criterion; Results, equation (3) for within-control ratios. [Journal article](https://doi.org/10.7554/eLife.46923).
