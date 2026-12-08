# Completeness of the list of 65 idoneal numbers, as a statement

The statement that every positive integer `n` that is not of the form `a * b + b * c + a * c` with
`0 < a < b < c` lies in `knownIdonealNumbers`, the 65 numbers listed there (`conjecture`).

As of 7 December 2026, the Lean statement `conjecture_holds` is not proved in this library, where it
is a wanted theorem (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The cited
implication assumes the Generalized Riemann Hypothesis: Kani's Theorem 22 (Weinberger) states
"(b) If the Generalized Riemann Hypothesis is true, then c(Δ) > 1 if Δ is a fundamental
discriminant with Δ < −5460", and his Corollary 23 adds: "Moreover, if GRH holds, then only case
(i) is possible, so Euler’s Conjecture 2 holds and thus there are precisely 65 idoneal numbers".
His Theorem 1 lists those 65 numbers, which are the numbers of `knownIdonealNumbers`, and his
Remark 35(b) gives Rains's characterization: "a number n ≥ 1 is idoneal if and only if the
Diophantine equation (3.7) xy + yz + zx = n has no solution in distinct positive integers
0 < x < y < z". Sutherland's record (read 7 December 2026) reports a checked Lean proof (source
archive sha256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc; Lean v4.33.1,
Mathlib v4.33.1) whose statements about Dirichlet L-functions, `LFunction_ne_zero_of_half_lt_re`,
`LFunction_eq_zero_re` and `LFunction_eq_zero_re_of_isPrimitive`, concern zeros with
`1 / 2 < s.re` or with `0 < s.re` and `s.re < 1`. That these statements give the cited hypothesis
is not proved here.

## Sources

- E. Kani, 'Idoneal numbers and some generalizations', Ann. Sci. Math. Québec 35 (2011) 197-227: §2.6, Prop. 17(a), Remark 18(a), Theorem 1, Theorem 22 (Weinberger), Corollary 23, Remark 24(b), Remark 35(b), https://www.labmath.uqam.ca/~annales/volumes/35-2/PDF/197-227.pdf (read 7 December 2026); A. Sutherland (MIT), 'RH Lean proof: verification files', https://math.mit.edu/~drew/grh/ (read 7 December 2026; page last updated 2026-11-27 17:27 UTC), archived at https://web.archive.org/web/20261128173007/https://math.mit.edu/~drew/grh/.
