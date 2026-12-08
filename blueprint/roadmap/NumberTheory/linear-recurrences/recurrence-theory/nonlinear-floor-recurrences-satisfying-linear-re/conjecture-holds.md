# Barker's linear recurrence for A022030, as a statement

For every natural number $n \ge 4$, the
sequence $a$ of OEIS A022030 satisfies $a(n) = 4a(n - 1) - a(n - 3) + a(n - 4)$, with the
subtraction taken in the natural numbers (truncated at $0$).

As of 7 December 2026, the Lean statement `conjecture_holds` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- OEIS Foundation Inc., The On-Line Encyclopedia of Integer Sequences, A022030, https://oeis.org/A022030 (read 7 December 2026): its definition, and its FORMULA line "Conjecture: a(n) = 4*a(n-1)-a(n-3)+a(n-4). G.f. = (4-x^2+x^3)/(1-4*x+x^3-x^4). - Colin Barker, Feb 16 2012".
