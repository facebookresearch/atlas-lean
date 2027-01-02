# Reduced Jacobian of a conserved-pool network (Lean definition)

For finite sets of metabolites $M$ and reactions $R$ and a natural number $q$,
let $B$ be a real matrix of size $|M| \times q$ and $N_R$ one of size $q \times |R|$.
Given real enzyme levels $e_i$, rate laws $f_i : \mathbb{R}^M \to \mathbb{R}$ and a
state $s \in \mathbb{R}^M$, let $E$ be the matrix of the derivative at $s$ of the flux
map $x \mapsto (e_i f_i(x))_{i \in R}$. The reduced Jacobian is $N_R E B$.
The Lean definition takes the derivative to be zero if the flux map is not differentiable at $s$.
It allows empty index sets and $q = 0$.

## Sources

- [K. Smallbone, E. Simeonidis, N. Swainston and P. Mendes, *Towards a genome-scale kinetic model of cellular metabolism* (Methods, Control analysis, equations (6) and (7)) (not read; unverified)](<https://doi.org/10.1186/1752-0509-4-6>) (not read; unverified).
