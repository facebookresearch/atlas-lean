# A concrete admissible Enflo parameter choice

For all sufficiently large m set n_m=floor((6/5)^m), t_m=binom(2n_m,n_m−1), and k_m=t_m². The cyclic enumeration then satisfies all admissible incidence bounds; sum_m1/n_m is finite and log(k_mt_m) grows geometrically.

## Proof sketch

The binomial logarithmic bounds give log(t_next)/log(t_m)→6/5. Then t_next/k_m→0, k_mt_m/(k_next t_next)→0 and v/t_m→0, all faster than1/n_next: the relevant exponents are6/5−2<0,3−3(6/5)<0 and3(6/5)−4<0. Apply the explicit overlap/balance estimates and discard a finite initial segment. This is the allowed a=6/5,gamma=2 specialization of the source parameter inequalities.

## Depends on

- [Cyclic enumeration of the incidence sets](enflo-cyclic-incidence-enumeration.md)

## Proof depends on

- [Overlap and balance estimates for the cyclic enumeration](enflo-cyclic-incidence-estimates.md)
- [Exponential growth of the Walsh-level cardinal](../walsh-estimates/enflo-walsh-cardinal-growth.md)

## Sources

- P. Enflo, A counterexample to the approximation problem in Banach spaces, Acta Mathematica130 (1973),309–317 — [source edition](https://doi.org/10.1007/BF02392270), Parameter inequalities(5) and complete final construction, printed pp316–317.
