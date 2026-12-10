# Regeneration process for evolutionary innovation

A new function requires a target sequence that is $k$ mutational steps away from a starting sequence; the intermediate steps are neutral and only the final product is favoured by selection. In the **regeneration process**, gene duplication or recombination generates a starting condition for the search at rate $w$. From the starting condition, $k$ mutational steps, each at rate $u$, are required to reach the target sequence, and at each step an inactivating mutation, at rate $v$, destroys the search. The frequency of the wild type is denoted by $x_0$. The frequencies of the intermediate steps in the search process are denoted by $x_i$. At steady state and assuming neutrality,

$$x_0 = \frac{v}{v + w}, \qquad x_i = \frac{w}{u}\,\frac{v}{v + w} \left(\frac{u}{v + u}\right)^{i}.$$

The search time is exponential in $k$ but not in the gene length $L$. A single search hits the target only after a time exponential in $L$, but the starting condition is regenerated all the time, with unsuccessful searches discarded, so only polynomially many searches in $L$ are needed to find the target with high probability.

Example: with $w = 10^{-7}$, $u = 10^{-9}$ and $v = 10^{-7}$ per cell division, "cells that have made as many as 10 steps toward the target have a frequency of about $5\times10^{-19}$ and are present on a planetary scale with a total cell number of the order on $10^{30}$."

## Remarks

The source reads its $x_{10}$ as the frequency of cells that "have made as many as 10 steps toward the target". On its own model in Figure 3(C), where the $k$ steps start from the starting condition, the class reached after $i$ steps has exponent $i+1$ in place of $i$ (see the Expansion).

The source adds: "Sexual reproduction and exchange of genetic material can further increase the efficiency of the search processes by a linear factor."

## Expansion

Derived here, not stated in the source. Assume that a destroyed search returns its cell to the wild type, which the normalization below needs, and leave out the target class. At steady state the starting class, class $1$ in the source's indexing, receives $w x_0$ and loses $(u + v)x_1$, so $x_1 = w x_0/(u+v)$; class $i \ge 2$ receives $u x_{i-1}$ and loses $(u+v)x_i$, so $x_i = x_{i-1}\,u/(u+v)$. Together $x_i = \frac{w x_0}{u}\left(\frac{u}{u+v}\right)^i$, which decays geometrically in $i$ with ratio $u/(u+v)$. The intermediate classes sum to $\frac{w x_0}{u+v}\cdot\frac{1}{1 - u/(u+v)} = \frac{w x_0}{v}$, and normalization $x_0(1 + w/v) = 1$ gives $x_0 = v/(v+w)$. In this indexing class $i$ has made $i-1$ of the $k$ steps, so the class that has made $i$ steps has frequency $\frac{w x_0}{u}\left(\frac{u}{u+v}\right)^{i+1}$. For the example, the source's $x_{10} = 100 \cdot \tfrac12 \cdot (1/101)^{10} \approx 4.5 \times 10^{-19}$, while the class that has made $10$ steps has frequency about $4.5\times10^{-21}$.

## Sources

- A. H. Knoll and M. A. Nowak, "The timetable of evolution", Science Advances 3(5) (2017), e1603076, section on evolutionary innovation: the caption of Figure 3 ("The regeneration process") and the paragraph after it, <https://doi.org/10.1126/sciadv.1603076>, PMCID: PMC5435417.
