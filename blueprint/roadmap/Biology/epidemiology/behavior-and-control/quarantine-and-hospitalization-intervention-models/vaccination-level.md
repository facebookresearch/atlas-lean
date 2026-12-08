# Maximal-vaccination level function

`vaccinationLevel β γ iM vM s i = F(s, i)` with
`F(s, i) = s + i - γ/β - i_M + (v_M/β) log (i / i_M) - (γ/β) log (β s / γ)`. Lean's conventions
apply: `log 0 = 0`, `log (-x) = log x` and `x / 0 = 0`.

## Sources

- Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (2), equation (3.4).
