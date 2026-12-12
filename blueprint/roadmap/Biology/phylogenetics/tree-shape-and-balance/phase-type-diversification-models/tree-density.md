# Tree Density

`treeDensity b d t T = limUnder atTop (fun n => truncatedDensity b d n t T)`: the
first-event density after removing the truncation. Outside the admissible parameter domain
this is the totalized `limUnder`; convergence on that domain is part of the result.
