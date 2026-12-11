# Conjecture refuted

Resolved false: Refuted. Beniamini-Lavee-Linial Theorem 2: no k-balanced permutations exist for
k>=4 (every k-pattern occurring C(n,k)/k! times). In the Lean definition (m<=n, every m-pattern
count equals Nat floor of n!/(m!^2 (n-m)!)), counts over all m-patterns sum to C(n,m), so
equality with the floor forces divisibility. The definition is then exactly m-balanced (n=m is
excluded automatically). So for m=4 there is no witness and the universal
existence-and-infinitude claim is false. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: G. Beniamini, N. Lavee, N. Linial, How
balanced can permutations be?, Combinatorica (2024), https://arxiv.org/abs/2306.16954. Moved
from `OpenConjectures/Combinatorics/PerfectlyMSymmetricPermutations`.
