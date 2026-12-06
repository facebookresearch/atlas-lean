# Solve VS

The bounded-depth form of solveVS. Each call independently samples a uniform
permutation and computes a basis of its witnesses. An exhausted budget or an oversized
oracle input gives `none`; the wanted result excludes these outcomes at budget `δ + 1`.
The basis oracle is defined only for sets of at most `δ * (δ + 1)` constraints.
