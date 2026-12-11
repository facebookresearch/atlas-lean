# Storage-indication function of a level pool

A level pool has a horizontal water surface, so a single stage $h$ (the pool elevation) fixes both its storage and its outflow. Both storage and discharge are read at that same water-surface elevation.

**Definition.** Take stages $h_0<h_1$ and, on $[h_0,h_1]$, a stage–storage function $S$ and a stage–outflow function $O$ that are continuous, with $S$ strictly increasing and $S(h_0)=0$, and $O$ nondecreasing and $O(h_0)=0$. Storage is a volume and outflow a volume per unit time, in one consistent set of units (for example m³ and m³/s). For a routing interval $\Delta t>0$ in the same time unit, the **storage-indication function** is

$$
N_{\Delta t}(h)=\frac{S(h)}{\Delta t}+\frac{O(h)}{2},\qquad h_0\le h\le h_1,
$$

a discharge, and its **working range** is the interval $[0,\,N_{\Delta t}(h_1)]$, where $N_{\Delta t}(h_1)=S(h_1)/\Delta t+O(h_1)/2$. Storage is counted from $h_0$, so water held below $h_0$, such as a permanent pool, is not included. The outflow may be constant on a range of stages, for instance $0$ below the lowest outlet. Any parameter of the pool state that meets these conditions can play the role of the stage; when storage is a continuous, strictly increasing function of outflow with zero storage at zero outflow, the outflow itself can, with $h_0=0$ and $O(h)=h$, as in a storage–outflow working table.

## Depends on

None.

## Proof depends on

None.

## Sources

- USDA Natural Resources Conservation Service, [*National Engineering Handbook*, Part 630 Hydrology, Chapter 17 “Flood Routing”](https://directives.nrcs.usda.gov//sites/default/files2/1720461124/Chapter%2017%20-%20Flood%20Routing.pdf) (210–VI–NEH, Amendment 69, April 2014): §630.1702(a)–(b), pp. 17–5 to 17–6, elevation–storage by accumulating average surface area times depth increment, and elevation–discharge from the lowest outlet, ending in "a table of elevations with the appropriate storage and discharge"; §630.1702(e)–(f), pp. 17–9 to 17–10, the level-pool assumption, equation 17–3 and its working curve of $O_2$ against $S_2/\Delta t+O_2/2$, and Table 17–2 of consistent units; Example 17–1, Table 17–5, p. 17–15, a working table indexed by outflow; Example 17–2, step 3, p. 17–22, storage counted above the first-stage spillway elevation.
- Federal Highway Administration, [*Urban Drainage Design Manual*](https://www.fhwa.dot.gov/engineering/hydraulics/Pubs/10009/10009.Pdf), Hydraulic Engineering Circular No. 22, 3rd edition, FHWA-NHI-10-009 (September 2009, revised August 2013), §8.5, Step 3, p. 8-40: storage indicator numbers $S_2/\Delta t+O_2/2$ tabulated against stage.
