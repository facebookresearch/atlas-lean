# ARG-Needle normalization of node times

ARG-Needle matches the times of ancestral nodes in an inferred ancestral recombination graph (ARG) to a reference distribution of coalescence times. Each non-leaf node counts once in the reference. In the inferred ARG, the weight of a parent time is the total span of all edges whose parent has that time.

**Reference times.** Pool the times of the non-leaf nodes of $1{,}000$ independent single-locus coalescent trees simulated under the input demographic model. Write these times in increasing order as $s_1,\ldots,s_Q$, with $Q\ge 1$. Define the reference quantile function $F$ on $[0,1]$ by linear interpolation between the points

$$(0,0),\qquad \left(\frac{2j-1}{2Q},s_j\right)\quad(1\le j\le Q),\qquad (1,1.05\,s_Q).$$

**Inferred times.** Take an inferred ARG with sample leaves at time zero. Let $0<t_1<\cdots<t_m$ be its distinct parent times, with $m\ge 1$. For each edge $e$, let $p(e)$ be its parent and $\ell(e)>0$ its span in base pairs. Writing $t(v)$ for the time of node $v$, set

$$d_i=\sum_{e:\,t(p(e))=t_i}\ell(e),\qquad q_i=\frac{\sum_{k<i}d_k+d_i/2}{\sum_{k=1}^m d_k}\quad(1\le i\le m).$$

**Normalization** replaces the time of every node at $t_i$ by $F(q_i)$. Sample times stay at zero and the edges keep their endpoints and genomic intervals.

## Depends on

- [Genome ARGs: interval-annotated inheritance graphs and their local trees](../genome-arg-interval-annotated-inheritance-graph.md)

## Sources

- B. C. Zhang, A. Biddanda, Á. F. Gunnarsson, F. Cooper and P. F. Palamara, [*Biobank-scale inference of ancestral recombination graphs enables genealogical analysis of complex traits*](https://pmc.ncbi.nlm.nih.gov/articles/PMC10181934/), Nature Genetics 55 (2023), 768–776 (PMC10181934.1), Methods, ARG normalization; Supplementary Note 1, pp. 10–11 (reference quantiles, edge spans and interpolation).
