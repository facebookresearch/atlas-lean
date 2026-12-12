# Class weights by the prefix recurrence

For a weight `ρ` in a commutative ring, let `w_b`
be the number of cohort positions on `h b` and `n_b = len (h b) - 1`. The class weights are
`R_0(a) = (1 - ρ + w_0 ρ) ^ n_0`, and for `b + 1`, with `w = w_{b+1}` and `n = n_{b+1}`,

$$R_{b+1}(a) = \rho\, (1 - \rho + w\rho)^n (A + B)
  + (1 - \rho) \left([a \ne b + 1]\, (1 - \rho)^n R_b(a) + c_n A\right),$$

where $A = \sum_{a' \in A_b} |S^{a'}_{b+1}|\, R_b(a')$,
$B = \sum_{a' \in A_b} (|S^{a'}_b| - |S^{a'}_{b+1}|)\, R_b(a')$ (in the ring), and $c_n$ is
`switchCoeff ρ w n`.

## Sources

- Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eqs. (6)–(8) (the recurrence for $R_b(\cdot)$ from $R_{b-1}(\cdot)$ with the shared sums $A$ and $A + B$ and the polynomials $f_s$, $f_t$; here the term $(1 - \rho)\, c_n A$ enters for every class, the new class $a = b + 1$ included).
