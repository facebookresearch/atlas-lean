# Probabilistic haplotyping by max-sum message passing

**Data.** Let $m$ heterozygous sites and $n$ reads be given by a phasing matrix $M \in \{0, 1, -\}^{n \times m}$ ($M_{ij}$ is the allele read $i$ shows at site $j$, or $-$ if it does not cover $j$) and an error matrix $Q \in [0, 1)^{n \times m}$ of per-base error probabilities, every read covering at least one site. Let $\mathrm{Po}(i) = \{j : M_{ij} \ne -\}$, and let $R_j = \{i : \min \mathrm{Po}(i) \le j \le \max \mathrm{Po}(i)\}$ be the reads spanning site $j$.

**Model.** The hidden variables are a haplotype $h \in \{0, 1\}^m$ (the other haplotype is its complement $\bar h$) and read origins $r \in \{0, 1\}^n$; write $h_j(r_i) = h_j$ if $r_i = 0$ and $\bar h_j$ if $r_i = 1$. The joint law is

$$P(r, h, o) = \prod_{i=1}^{n} \prod_{j \in \mathrm{Po}(i)} P(o_{ij} \mid r_i, h_j) \prod_i P(r_i) \prod_j P(h_j), \qquad P(o_{ij} \mid r_i, h_j) = \begin{cases} 1 - Q_{ij} & o_{ij} = h_j(r_i),\\ Q_{ij} & o_{ij} \ne h_j(r_i),\end{cases}$$

with uniform priors except $P(h_1 = 0) = 1$, which removes the $h \leftrightarrow \bar h$ symmetry.

**Junction tree.** The clusters $C_j = \{h_j\} \cup \{r_i, o_{ij} : i \in R_j\}$, $j = 1, \dots, m$, joined in a path in order of $j$, form a valid junction tree: every factor lies in one cluster, and since a read's span is an interval, $r_l \in C_x \cap C_y$ with $x \le z \le y$ implies $r_l \in C_z$ (running intersection).

**Recursion.** With $R_{j \cap j+1} = R_j \cap R_{j+1}$, $R_{j \setminus j+1} = R_j \setminus R_{j+1}$, and $M_0 \equiv 0$, the max-sum messages are

$$M_j(r_{R_{j \cap j+1}}) = \max_{h_j}\, \max_{r_{R_{j \setminus j+1}}} \Bigl( \sum_{i \in R_j} \log P(o_{ij} \mid r_i, h_j) + M_{j-1}(r_{R_{j-1 \cap j}}) \Bigr),$$

and the maximum of the likelihood $P(o = M \mid r, h)$ over $(h, r)$ is the same expression at $j = m$ maximized over all of $R_m$, written $M_m(\emptyset)$; argmax tables of the messages exist, and the haplotype and read origins backtracked from any of them attain this maximum. The likelihood is unchanged when $h$ and $r$ are both complemented, and with the priors above and $m \ge 1$, the maximum of $\log P(r, h, o = M)$ over $(h, r)$ is $M_m(\emptyset) + \log 2^{-(n + m - 1)}$.

**Running time.** With coverage $\kappa = \max_j |R_j|$, the tabulated algorithm returns $M_m(\emptyset)$ and, if there is at least one read, takes at most $3 m \kappa 2^{\kappa + 1}$ units of time, counting one unit for each evaluation of a term $\log P(o_{ij} \mid r_i, h_j)$, for each candidate $(h_j, U)$ of a message value (reading the previous message, one addition and one comparison), for each stored message value and for each site, with constant-time table access; the span sets and the read positions used to index the preceding table are taken as given, and their construction is not included in this bound.

**Minimum error correction as a special case.** If $Q_{ij} \equiv q \in (0, \tfrac12)$, then

$$\log P(o = M \mid r, h) = N \log(1 - q) - \log\frac{1 - q}{q} \cdot \#\{(i, j) : j \in \mathrm{Po}(i),\ M_{ij} \ne h_j(r_i)\}, \qquad N = \sum_i |\mathrm{Po}(i)|,$$

so the maximum likelihood $(h, r)$ is exactly a minimum error correction (MEC) solution: the bipartition of reads and haplotype pair that requires the fewest allele flips.

## Remarks

The running time is linear in the number of sites and exponential only in the coverage.

The source's claims beyond the statement above. Kuleshov, Section 4.4.2: "In sum-product message passing, clusters of variables pass to each other information about their local probability distribution; after two rounds of message passing (referred to as ‘forwards’ and ‘backwards’), the clusters become calibrated and can be queried for various probabilities." Section 4.4.3: "One such score is the posterior probability $P(h_j \mid O_{1:m})$. It represents the probability that $h_j$ was determined correctly with respect to $h_1$".

## Sources

- V. Kuleshov, "Probabilistic single-individual haplotyping", Bioinformatics 30 (2014) i379–i385, Sections 4.1–4.4 (Definitions 1–3, Lemma 1, Equation (1), running time), <https://doi.org/10.1093/bioinformatics/btu484> (PMC4147930).
