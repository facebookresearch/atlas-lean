# Conjecture refuted

Claimed not to hold (unrefereed): APSSV Theorem 2.1: for fixed r >= 3, k >= 4 and n >= 72, F_{r,k}(n) >= n^2/12 -
10n/3, where F is the maximum number of ordinary lines of an n-point set with at most k-1 points
per line and no r points pairwise spanning ordinary lines. That set is a witness that
Threshold(3,4,n,m) fails for every m <= F, so f_threshold(3,4,n) >= n^2/12 - 10n/3 + 1 for all n
>= 72, contradicting the Lean O(n) claim at r = 3, k = 4. The Lean NoKCollinear, ordinaryCount
and HasOrdinaryClique match the paper's definitions. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: B. Alexeev, M.
Putterman, M. Sawhney, M. Sellke, G. Valiant, Short proofs in combinatorics, probability and
number theory II, arXiv:2604.06609 (8 Apr 2026), Section 2, Theorem 2.1,
https://arxiv.org/abs/2604.06609v1; T. F. Bloom, Erdos Problem #960 (accessed 26 Nov 2026),
https://www.erdosproblems.com/960. Moved from
`OpenConjectures/Combinatorics/ErdosProblem960Question2`.
