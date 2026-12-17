# Equal mapping qualities give E-step weights proportional to πⱼθⱼ

If fragment `i` is
ambiguous (`1 < #(D.aligned i)`), `c > 0` and `D.q i j = c` for every `j ∈ D.aligned i`, then for
every `j`, writing $A_i$ for `D.aligned i`,

$$\texttt{D.eStep}\ \pi\ \theta\ i\ j
  = \frac{[j \in A_i]\, \pi_j \theta_j}{\sum_{k \in A_i} \pi_k \theta_k},$$

where $[j \in A_i]$ is $1$ if $j \in A_i$ and $0$ otherwise.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model" (likelihood of an ambiguous fragment) and "Parameter estimation and fragment reassignment by EM" (E-step display).
