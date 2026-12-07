# The ICL formula

For parameters `θ` over genomes indexed by a finite type `G` with
`N = card G`, and a matrix `X : Fin F → G → Bool`, `iclCriterion θ X` equals

$$\sum_{i} \log \sum_{k} \pi_k \prod_{j} \varepsilon_{kj}^{|X_{ij} - \mu_{kj}|}
  (1 - \varepsilon_{kj})^{1 - |X_{ij} - \mu_{kj}|}
  - \tfrac12 K (N + 2) \log F + \sum_{i} \sum_{k} t_{ik} \log t_{ik},$$

where `t_ik = posterior joint θ (X i) k`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Selection of the optimal number of partitions (K)".
