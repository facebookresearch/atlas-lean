# Robertson's selection limit theorem in finite populations

This node covers A. Robertson's selection limit theorem (1960) determining the ultimate total response to directional truncation selection in a finite diploid population of effective size $N_e$ without new mutations. Consider an additive quantitative trait controlled by unlinked biallelic loci where each locus $k$ has small selective advantage $s_k = i\, a_k / \sigma_P$ (with $2 N_e s_k \ll 1$) and initial frequency $p_k$. Using the first-order expansion of Kimura's fixation probability $u(p_k) = p_k + 2 N_e s_k p_k(1 - p_k) + O((N_e s_k)^2)$, Robertson proved that the expected total cumulative advance from generation $0$ until eventual fixation at all loci satisfies

$$
R_\infty = 2 N_e\, R_1,
$$

where $R_1 = i h^2 \sigma_P$ is the expected response in the first generation, with half of the total limit attained in approximately $1.4 N_e$ generations (and for arbitrary selection intensity $N_e s$, $R_\infty$ is maximized at truncation proportion $p = 1/2$).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Additive multilocus quantitative trait model under truncation selection of intensity $i$ and effective size $N_e$, relating single-locus selection coefficient $s_k = i a_k / \sigma_P$ to first-generation response $R_1$.
2. Small-$N_e s$ expansion of Kimura's fixation probability $u(p) = (1 - e^{-4 N_e s p}) / (1 - e^{-4 N_e s})$ to first order in $N_e s$.
3. Summation across independent additive loci proving $R_\infty = 2 N_e R_1$, together with the optimal selection proportion $p = 1/2$ maximizing $N_e i$ when effective size is proportional to the selected fraction.

## Sources

- A. Robertson, "A theory of limits in artificial selection", *Proceedings of the Royal Society of London B* 153 (1960), 234–249.
- D. S. Falconer and T. F. C. Mackay, *Introduction to Quantitative Genetics*, 4th ed., Longman, Harlow, 1996, Chapter 12.
