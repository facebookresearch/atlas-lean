# The ICL of a PPanGGOLiN fit is at most its BIC

For parameters `θ` and a
presence/absence matrix `X : Fin F → G → Bool`, `iclCriterion θ X ≤ bicCriterion θ X`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Selection of the optimal number of partitions (K)" (ICL as BIC penalized by the entropy).
