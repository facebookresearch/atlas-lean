# Admissible Enflo incidence data

Take positive integers n_m,k_m, t_m=binom(2n_m,n_m−1), and M_m={1,…,k_m} times $W_{n_m+1}$. For $each1≤j≤k_{m+1}$, choose $N_{m,j}⊂M_m$ of size $t_{m+1}$ and a bijection to $W_{n_{m+1}−1}$. Require pairwise $overlaps≤t_{m+1}/(2n_{m+1})$, overlap with any current $block≤min(t_{m+1}/n_{m+1},t_m/n_m)$, and normalized membership-count L1 $error≤1/n_{m+1}$.

## Construction

The membership count is $a_m(e)=#\{j:e∈N_{m,j}\}$; its error is $sum_{e∈M_m}|1/(k_mt_m)−a_m(e)/(k_{m+1}t_{m+1})|$. These are a strengthened sufficient form of the incidence conditions used by the local trace tests.

## Depends on

- [Walsh levels for Enflo’s construction](../walsh-estimates/enflo-walsh-levels.md)

## Sources

- P. Enflo, A counterexample to the approximation problem in Banach spaces, Acta Mathematica130 (1973),309–317 — [source edition](https://doi.org/10.1007/BF02392270), Conditions1–6, printed pp314–315.
