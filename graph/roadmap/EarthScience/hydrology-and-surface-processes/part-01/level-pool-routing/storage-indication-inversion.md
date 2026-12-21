# Reading the outflow from a storage-indication value

The storage-indication curve, not the outlet rating alone, determines the stage after a routing step. A flat stretch of the outlet rating need not make the stage ambiguous.

**Lemma.** Let a level pool on $[h_0,h_1]$ and a routing interval $\Delta t>0$ have [storage-indication function](storage-indication-function.md) $N=N_{\Delta t}$, and let $v$ be a real number. There is a stage $h\in[h_0,h_1]$ with $N(h)=v$ if and only if $0\le v\le N(h_1)$, and that stage is then unique; write it $N^{-1}(v)$. Hence the outflow $O(N^{-1}(v))$ and the storage $S(N^{-1}(v))$ are single-valued functions of $v$ on the working range $[0,N(h_1)]$, also where $O$ is constant on a range of stages, and they satisfy $0\le O(N^{-1}(v))\le 2v$ and $0\le S(N^{-1}(v))\le v\,\Delta t$. A value $v<0$ or $v>N(h_1)$ is the storage-indication value of no stage of the pool: outside its working range the working curve gives no outflow.

## Why the inverse is unique

The sum defining $N$ is continuous. If two stages are ordered strictly, the storage term divided by the positive time step strictly increases, while the outflow term cannot decrease. Hence $N$ strictly increases. Its endpoint values are $0$ and $N(h_1)$, so the intermediate value theorem supplies a stage for each value in that closed interval; apply uniqueness of the zero of $h\mapsto N(h)-v$. The two bounds follow by dropping the other nonnegative term in the expression for $v$. These conclusions use the stated rating-curve hypotheses, not all possible reservoir geometries.

## Depends on

- [Storage-indication function of a level pool](storage-indication-function.md)

## Proof depends on

- [Storage-indication function of a level pool](storage-indication-function.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Root uniqueness](../../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/root-unique-of-strict-mono-on.md)

## Sources

- USDA Natural Resources Conservation Service, [*National Engineering Handbook*, Part 630 Hydrology, Chapter 17 “Flood Routing”](https://directives.nrcs.usda.gov//sites/default/files2/1720461124/Chapter%2017%20-%20Flood%20Routing.pdf) (210–VI–NEH, Amendment 69, April 2014): §630.1702(f), p. 17–10, "A working curve (tabular and/or plotted) of $O_2$ against $(S_2/\Delta t)+(O_2/2)$ is necessary for solving the equation"; Example 17–1, steps 4 and 7, pp. 17–14 and 17–17, where each outflow is read from the working table of Table 17–5.
- Federal Highway Administration, [*Urban Drainage Design Manual*](https://www.fhwa.dot.gov/engineering/hydraulics/Pubs/10009/10009.Pdf), Hydraulic Engineering Circular No. 22, 3rd edition, FHWA-NHI-10-009 (September 2009, revised August 2013), §8.5, Steps 4 and 6e, pp. 8-40 to 8-41: the storage indicator curve is entered with $S_2/\Delta t+O_2/2$ to obtain $O_2$.
