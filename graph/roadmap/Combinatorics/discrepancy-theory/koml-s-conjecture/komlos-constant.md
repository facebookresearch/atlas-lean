# Komlós constant

The Komlós constant is the supremum, over all integers $n \ge 1$, of the
Komlós constant in dimension $n$, namely the supremum of the discrepancy of $A$ over all real
$n \times n$ matrices $A$ whose columns all have Euclidean norm at most $1$. It is taken in
$[0, \infty]$.

## Remarks

The source's claims beyond the statement above.

The Komlós conjecture was first proved by Shengtao Guo, Ethan X. Fang and Junwei Lu, "Vector Balancing via Directional Total Variation", arXiv:2609.11189 (2026), with the constant 3√(2π) (not read; unverified). The proof here follows Sankeerth Rao Karingula and Shachar Lovett, "An elementary proof of the Komlós conjecture", arXiv:2609.20979 (2026), §3 and §4, in a discrete integer-grid variant with the constant 1201. An earlier Lean formalisation of the Karingula–Lovett proof is due to Gabriel Dahia (Komlós conjecture, registered in Palomar as PALOMAR-2026-09-18-000003, 18 September 2026) (not read; unverified). This proof makes no claim of independence or priority.

Both the [Bansal–Jiang bound for the Komlós problem](bansal-jiang2025-quarter-log-upper-bound-2.md) and the $o(\sqrt{\log n})$ statement ([Bansal–Jiang improvement on Banaszczyk's Komlós bound](bansal-jiang2025-little-sqrt-log-upper-b-2.md)) follow from this dimension-free bound.

## Sources

- [Shengtao Guo, Ethan X. Fang and Junwei Lu, *Vector Balancing via Directional Total Variation*, arXiv:2609.11189 (2026)][guo2026vector].
- [Sankeerth Rao Karingula and Shachar Lovett, *An elementary proof of the Komlós conjecture*, arXiv:2609.20979 (2026) (§3 and §4)][karingula2026elementary].
- Nikhil Bansal and Haotian Jiang, *Decoupling via affine spectral-independence: Beck–Fiala and Komlós bounds beyond Banaszczyk*, arXiv:2508.03961 (2025), abstract and Theorem `thm:Komlos`.
