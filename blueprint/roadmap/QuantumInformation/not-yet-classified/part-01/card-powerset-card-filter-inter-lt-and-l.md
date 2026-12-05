# Random-sampling error bound for the full BB84 test event

**Random-sampling error bound for the full BB84 test event** (Nielsen & Chuang, Exercise
12.27). The exponential bound `p ≤ (2 n + 1) * 2 ^ (-ε² n / 4)` holds for the full event of the
exercise — *fewer than `s` errors on the check bits `C`* **and** *more than `t` errors on the
untested rest `S \ C`*.

Here `(E \ C).card` counts errors on the untested bits `S \ C` (as `E ⊆ S`), which is the
exercise's count of more than `(δ + ε) n` errors among the remaining `n` bits.

Lean variant: the source's hypothesis `ε * n ≤ E.card - 2 * (s - 1)`, a lower bound on the total
number of errors, is replaced by the exercise's separation `s + ε * n ≤ t` between the two
thresholds (`δ n` and `(δ + ε) n`). The source's hypothesis excludes valid instances of the
exercise: with `t = s + ε * n` and `E.card = t + 1`, it forces `s ≤ 3`.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 12.27; formalized by Axiomatic AI as `Finset.card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow` in `AxQM/ToMathlib/InformationTheory/RandomSamplingErrorBound.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band moderate).
