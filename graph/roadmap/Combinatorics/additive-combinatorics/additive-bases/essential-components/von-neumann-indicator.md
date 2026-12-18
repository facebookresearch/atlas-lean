# Von Neumann's Inequality

**Von Neumann's Inequality** (specialized to indicator vectors):
    For `M ≥ 2N`, `E, C ⊆ {1, …, N}` and a polynomial of degree `≤ M/2`:
    |shiftBilinForm a E C d| ≤ maxPolyOnGrid a d M · √|E| · √|C|

Proof via DFT:
    1. Express LHS as (1/M) ∑_l P(ω^l) F(l) conj(G(l))
    2. Apply Cauchy-Schwarz: ≤ max|P| · √(∑|F|²/M) · √(∑|G|²/M)
    3. By Parseval: (1/M)∑|F|² = |E|, (1/M)∑|G|² = |C|
