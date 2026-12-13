# Erdős Problem 781, cubic order of the wave number, as a statement

For natural numbers $k$ and $n$, say
that $n$ forces a $k$-term wave if every colouring of $\{1, \dots, n\}$ with two colours has a
monochromatic $k$-term descending wave. There are real numbers $c > 0$ and $C$ such that for all
sufficiently large $k$, every natural number $n$ that forces a $k$-term wave satisfies
$n \ge c k^3$, and the natural number $\lfloor \max(C k^3, 0) \rfloor$ forces a $k$-term wave.
Writing $f(k)$ for the least $n$ that forces a $k$-term wave, this says $f(k) \asymp k^3$.

## Sources

- T. F. Bloom, Erdős Problems, Problem #781, https://www.erdosproblems.com/781 (listed as "disproved (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); resolution: Noga Alon and Joel Spencer, Ascending waves, J. Combin. Theory Ser. A 52 (1989), 275-287; Tom C. Brown, Paul Erdős and Allen R. Freedman, Quasi-progressions and descending waves, J. Combin. Theory Ser. A 53 (1990), 81-95, Alon-Spencer Theorem 1.1: c_1 k³ ≤ f(k) ≤ c_2 k³ for all k ≥ 1, the upper bound being Brown, Erdős and Freedman's f(k) ≤ k³/3 - 4k/3 + 3; Brown, Erdős and Freedman also proved k² - k + 1 ≤ f(k) and asked whether it is the exact value, and Alon and Spencer: 'Here we show that this is false', https://web.math.princeton.edu/~nalon/PDFS/Publications1/Ascending%20waves.pdf.
