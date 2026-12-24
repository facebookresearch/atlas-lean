# Misorientation of a segregating site

At a biallelic site in a sample of $n \ge 2$ gene copies, let $j$ be the number carrying the derived allele, with $1 \le j < n$. Polarization assigns one of the two alleles the ancestral state. With error probability $\varepsilon \in [0,1]$, the recorded derived count is

$$j^{\mathrm{obs}} = \begin{cases}
j & \text{if the assignment is correct (probability }1-\varepsilon\text{)}, \\
n-j & \text{if the assignment is wrong (probability }\varepsilon\text{)}.
\end{cases}$$

For a finite set of segregating sites, the true unfolded spectrum $\xi_i$ counts the sites with $j=i$ and the recorded spectrum $\xi^{\mathrm{obs}}_i$ counts those with $j^{\mathrm{obs}}=i$, for $1 \le i < n$.

## Sources

- K. Zeng, B. C. Jackson and H. J. Barton, *Methods for Estimating Demography and Detecting Between-Locus Differences in the Effective Population Size and Mutation Rate*, Molecular Biology and Evolution 36 (2019), 423–433, New Approach, last paragraph of The General Model without Divergence Data and paragraph introducing Eq. (1) in Dealing with Polarization Errors. <https://pmc.ncbi.nlm.nih.gov/articles/PMC6409433/>
- P. Tataru, M. Mollion, S. Glémin and T. Bataillon, *Inference of Distribution of Fitness Effects and Proportion of Adaptive Substitutions from Polymorphism Data*, Genetics 207 (2017), 1103–1119, Method, Notations and assumptions and the paragraph preceding Eq. (7). <https://pmc.ncbi.nlm.nih.gov/articles/PMC5676230/>
