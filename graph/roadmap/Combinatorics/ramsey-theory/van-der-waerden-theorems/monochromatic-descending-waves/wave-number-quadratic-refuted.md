# Negation of Erdős Problem 781, as a statement

For natural numbers $k$ and $n$, say that $n$ forces a $k$-term
wave if every colouring of $\{1, \dots, n\}$ with two colours has a monochromatic $k$-term
descending wave. It is not the case that for every natural number $k \ge 1$ the number
$k^2 - k + 1$ forces a $k$-term wave and the number $k^2 - k$ does not. Writing $f(k)$ for the
least $n$ that forces a $k$-term wave, this says that $f(k) \ne k^2 - k + 1$ for some $k \ge 1$.

As of 7 December 2026, the Lean statement `waveNumberQuadratic_refuted` is proved in this library
(Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
In their notation for ascending waves, N. Alon and J. Spencer, Ascending waves, J. Combin. Theory
Ser. A 52 (1989), 275–287, doi 10.1016/0097-3165(89)90033-2, answer Brown, Erdős and Freedman's
question whether $k^2 - k + 1$ is the exact value: "Here we show that this is false".

## Sources

- T. F. Bloom, Erdős Problems, Problem #781, https://www.erdosproblems.com/781; Noga Alon and Joel Spencer, Ascending waves, J. Combin. Theory Ser. A 52 (1989), 275-287, p. 276 and Theorem 1.1, https://web.math.princeton.edu/~nalon/PDFS/Publications1/Ascending%20waves.pdf; Tom C. Brown, Paul Erdős and Allen R. Freedman, Quasi-progressions and descending waves, J. Combin. Theory Ser. A 53 (1990), 81-95.
