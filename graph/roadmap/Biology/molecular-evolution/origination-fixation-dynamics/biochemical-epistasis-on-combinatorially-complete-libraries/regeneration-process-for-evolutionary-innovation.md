# Regeneration process for evolutionary innovation

A new function requires a target sequence that is $k$ mutational steps away from a starting sequence; the intermediate steps are neutral and only the final product is favoured by selection. In the **regeneration process**, gene duplication or recombination generates a starting condition for the search at rate $w$. From the starting condition, $k$ mutational steps, each at rate $u$, are required to reach the target sequence, and at each step an inactivating mutation, at rate $v$, destroys the search. The frequency of the wild type is denoted by $x_0$. The frequencies of the intermediate steps in the search process are denoted by $x_i$. At steady state and assuming neutrality,

$$x_0 = \frac{v}{v + w}, \qquad x_i = \frac{w}{u}\,\frac{v}{v + w} \left(\frac{u}{v + u}\right)^{i}.$$

The search time is exponential in $k$ but not in the gene length $L$. A single search hits the target only after a time exponential in $L$, but the starting condition is regenerated all the time, with unsuccessful searches discarded, so only polynomially many searches in $L$ are needed to find the target with high probability.

Example: with $w = 10^{-7}$, $u = 10^{-9}$ and $v = 10^{-7}$ per cell division, "cells that have made as many as 10 steps toward the target have a frequency of about $5\times10^{-19}$ and are present on a planetary scale with a total cell number of the order on $10^{30}$."

## Remarks

The source reads its $x_{10}$ as the frequency of cells that "have made as many as 10 steps toward the target".

The source adds: "Sexual reproduction and exchange of genetic material can further increase the efficiency of the search processes by a linear factor."

## Sources

- A. H. Knoll and M. A. Nowak, "The timetable of evolution", Science Advances 3(5) (2017), e1603076, section on evolutionary innovation: the caption of Figure 3 ("The regeneration process") and the paragraph after it, <https://doi.org/10.1126/sciadv.1603076>, PMCID: PMC5435417.
