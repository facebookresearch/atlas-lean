# Conjecture holds

Resolved true: de Boor-Pinkus prove Erdos's conjecture: for nodes a=t_0<...< t_n=b, min_i
lambda_i(t) <= lambda* (optimal Lebesgue constant) <= max_i lambda_i(t). Applied on the hull
[x_1,x_n] (Lebesgue function is affine invariant), the min over interior intervals is <=
lambda\*\_n <= Chebyshev-node Lebesgue constant <= (2/pi) log n + O(1) (erdosproblems 1129).
Upsilon's min also ranges over the end intervals, so it is at most that. erdosproblems.com/1130
states exactly this consequence. Lean: exists C>0, all n>=2, distinct nodes in [-1,1], sorted y
and an i with lebesgueFunction <= C log n on [z_i,z\_\{i+1\}]; log n >= log 2 absorbs O(1).
Polarity holds. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: Erdos Problems #1130 (maintained; status proved),
https://www.erdosproblems.com/1130; C. de Boor and A. Pinkus, J. Approx. Theory 24 (1978)
289-303 (MRC Tech. Summary Report 1756, 1977, read via DTIC),
https://doi.org/10.1016/0021-9045(78)90014-X; Erdos Problems #1129,
https://www.erdosproblems.com/1129. Moved from `OpenConjectures/Combinatorics/ErdosProblem1130`.
