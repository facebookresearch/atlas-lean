# Uniform-link recombination update

For each ancestor $a\in P$, let $s_a$ be the smallest left endpoint and $e_a$ the largest right endpoint of its segments. An available link is a pair $(a,k)$ with integer $s_a<k<e_a$, denoting the boundary between sites $k-1$ and $k$ in ancestor $a$. This includes boundaries in gaps between its segments. The total number of available links is $L=\sum_{a\in P}(e_a-s_a-1)$. For a constant per-link recombination rate $q\ge 0$ per generation in a diploid model of effective population size $N_e>0$, put $\rho=4N_e q(m-1)$. In the time units in which common-ancestor events have total rate $|P|(|P|-1)$, recombination events have total rate $\rho L/(m-1)$. When this rate is positive and a recombination occurs, choose one of the $L$ pairs uniformly. Replace its ancestor $a$ by two ancestors: the first gets each segment restricted to $[0,k)$, and the second gets each segment restricted to $[k,m)$. Discard empty restrictions and preserve the node label on every retained piece.

## Depends on

- [Ancestral segment state in Hudson’s algorithm](ancestral-segment-state.md)

## Proof depends on

None.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, “Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes,” PLoS Computational Biology 12 (2016), e1004842, doi:10.1371/journal.pcbi.1004842, Introduction, p. 2, and “Efficient coalescent simulation,” subsection “Hudson’s algorithm with sparse trees,” p. 5.
