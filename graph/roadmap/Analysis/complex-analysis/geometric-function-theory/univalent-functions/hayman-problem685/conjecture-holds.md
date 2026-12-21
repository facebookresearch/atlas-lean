# Conjecture holds

Resolved true: The source's question is exactly the coefficient-functional case: 'For the
coefficient functional Lambda_n(f) = a_n, show that ... Lambda_n(f^3)/[Lambda_n(f^2)]^2 is real
(true for n = 2..6)'. By de Branges (|a_n| <= n with equality only for Koebe rotations,
Hayman-Lingham Problem 6.1 / Update 6.1), a maximizer of Re a_n over S is f = conj(w) k(w z)
with w^(n-1) = 1; then Lambda_n(f^3)/Lambda_n(f^2)^2 = w^(1-n) [k^3]_n/[k^2]_n^2, which is real.
So the Lean target holds for every n >= 2. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: W. K. Hayman, E. F. Lingham, Research
Problems in Function Theory (2018), Problem 6.85 (P. L. Duren), Update 6.85 ('See Update 6.1'),
Problem 6.1 and Update 6.1, https://arxiv.org/abs/1809.07200; L. de Branges, A proof of the
Bieberbach conjecture, Acta Math. 154 (1985) 137-152, https://doi.org/10.1007/BF02392821. Moved
from `OpenConjectures/Analysis/HaymanProblem685`.
