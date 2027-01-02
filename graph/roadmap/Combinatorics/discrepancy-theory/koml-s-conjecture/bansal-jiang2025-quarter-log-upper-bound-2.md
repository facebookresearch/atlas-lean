# Bansal–Jiang bound for the Komlós problem

There are a real constant $c > 0$, a natural
number $p$ and a natural number $N \ge 3$ such that for every natural number $n \ge N$, the
Komlós constant in dimension $n$ is at most $c (\log n)^{1/4} (\log \log n)^p$, where $\log$ is
the natural logarithm.

## Remarks

The source's claims beyond the statement above.

The Komlós conjecture was first proved by Shengtao Guo, Ethan X. Fang and Junwei Lu, "Vector Balancing via Directional Total Variation", arXiv:2609.11189 (2026), with the constant 3√(2π) (not read; unverified). The proof here follows Sankeerth Rao Karingula and Shachar Lovett, "An elementary proof of the Komlós conjecture", arXiv:2609.20979 (2026), §3 and §4, in a discrete integer-grid variant with the constant 1201. An earlier Lean formalisation of the Karingula–Lovett proof is due to Gabriel Dahia (Komlós conjecture, registered in Palomar as PALOMAR-2026-09-18-000003, 18 September 2026) (not read; unverified). This proof makes no claim of independence or priority.

This statement (with $p = 0$) and the $o(\sqrt{\log n})$ statement ([Bansal–Jiang improvement on Banaszczyk's Komlós bound](bansal-jiang2025-little-sqrt-log-upper-b-2.md)) both follow from the dimension-free bound `1201`.

## Sources

- Nikhil Bansal and Haotian Jiang, *Decoupling via affine spectral-independence: Beck–Fiala and Komlós bounds beyond Banaszczyk*, arXiv:2508.03961 (2025), abstract (the $\widetilde{O}(\log^{1/4} n)$ bound, where $\widetilde{O}$ hides factors polynomial in $\log \log n$).
- [Shengtao Guo, Ethan X. Fang and Junwei Lu, *Vector Balancing via Directional Total Variation*, arXiv:2609.11189 (2026)][guo2026vector].
- [Sankeerth Rao Karingula and Shachar Lovett, *An elementary proof of the Komlós conjecture*, arXiv:2609.20979 (2026) (§3 and §4)][karingula2026elementary].
- *Optimization Constants in Mathematics* (crowdsourced repository started by Terence Tao), constant $C_{24a}$, Komlós discrepancy constant, https://teorth.github.io/optimizationproblems/constants/24a.html.
