# Regeneration process for evolutionary innovation

A new function requires a target sequence that is $k$ mutational steps away from a starting sequence; the intermediate steps are neutral and only the final product is favoured by selection. In the **regeneration process**, the classes are the wild type, class $0$, and the sequences of the search. Gene duplication or recombination produces the starting sequence from the wild type at rate $w$, forming class $1$; a sequence of class $i \ge 1$ takes one more step towards the target at rate $u$, moving to class $i + 1$, and is destroyed by an inactivating mutation at rate $v$, returning to class $0$. Under neutrality the class frequencies $x_i$, $i = 0, 1, 2, \dots$ (ignoring the target class), change only by these flows: the net flow into class $0$ is $v \sum_{j \ge 1} x_j - w x_0$, into class $1$ it is $w x_0 - (u + v) x_1$, and into class $i + 2$ it is $u x_{i+1} - (u + v) x_{i+2}$. A *[steady state](../is-steady-state.md)* is a sequence of real numbers $(x_i)_{i \ge 0}$ with zero net flow into every class.

**Theorem.** For positive rates $w$, $u$ and $v$, exactly one steady state has a series that converges with sum $1$.

## Remarks

The source's claims beyond the statement above.

The frequencies at steady state, assuming neutrality (Fig. 3, legend): $x_0 = v/(v + w)$ and $x_i = (w/u)\,(v/(v + w))\,(u/(v + u))^i$.

The source adds that sexual reproduction, together with genetic exchange, can raise the efficiency of searching further, by a linear factor.

## Sources

- A. H. Knoll and M. A. Nowak, "The timetable of evolution", Science Advances 3(5) (2017), e1603076, section on evolutionary innovation: the caption of Figure 3 ("The regeneration process") and the paragraph after it, <https://doi.org/10.1126/sciadv.1603076>, PMCID: PMC5435417. The source describes the process in words and states the steady-state frequencies under neutrality; the flow equations, and that exactly one steady state has total frequency $1$, are derived here.
