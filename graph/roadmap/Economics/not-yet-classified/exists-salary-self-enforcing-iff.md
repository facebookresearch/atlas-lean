# Self-enforcing relational employment contracts

An upstream and a downstream party, both
risk neutral with interest rate `r > 0` per period, trade a good produced each period with an
asset. Under the upstream party's actions `a`, at cost `c(a)`, an outcome has labels
`i, j ∈ {H, L}` and associated values `Q_i` to the downstream party and `P_j` in the alternative
use. Its real weight `w_{ij}(a)` is the product of the two label weights: `q(a)` for `i = H` or
`1 - q(a)` for `i = L`, and `p(a)` for `j = H` or `1 - p(a)` for `j = L`.
Write `ΔQ = Q_H - Q_L` and `ΔP = P_H - P_L`. Under spot outsourcing with the actions `a^SO`
the price is `(Q_i + P_j) / 2`,
so the upstream party gets `U_SO = (1/2)[Q_L + q ΔQ] + (1/2)[P_L + p ΔP] - c` and the downstream
party `D_SO = (1/2)[Q_L + q ΔQ] - (1/2)[P_L + p ΔP]`, with `q, p, c` at `a^SO`, and the surplus is
`S_SO = Q_L + q(a^SO) ΔQ - c(a^SO)`; under spot employment the upstream party gets `U_SE = 0`, the
downstream party `D_SE = Q_L`, and the surplus is `S_SE = Q_L`. A relational-employment contract
`(s, {b_{ij}})`, under which the downstream party owns the asset, pays the salary `s` each period
and the bonus `b_{ij}` on the outcome labelled `(i, j)`; with the actions `a^RE` the
upstream party gets `U_RE = s + ∑_{i,j} b_{ij} w_{ij}(a^RE) - c(a^RE)`, the downstream
party `D_RE = Q_L + q(a^RE) ΔQ - (U_RE + c(a^RE))`, and the surplus is
`S_RE = Q_L + q(a^RE) ΔQ - c(a^RE)`. With trigger strategies, a party that reneges triggers spot
governance forever, under an ownership that is then efficient: if the downstream party keeps the
asset (`S_SO ≤ S_SE`), the contract is self-enforcing when `-b_{ij} + D_RE / r ≥ D_SE / r` and
`b_{ij} + U_RE / r ≥ U_SE / r` for all `i, j`; if he sells it to the upstream party at a price `π`
(`S_SE ≤ S_SO`), when `-b_{ij} + D_RE / r ≥ D_SO / r + π` and `b_{ij} + U_RE / r ≥ U_SO / r - π`
for all `i, j`. Then for given bonuses there is a salary `s` for which the contract is
self-enforcing if and only if
`max_{i,j} b_{ij} - min_{i,j} b_{ij} ≤ (S_RE - max(S_SE, S_SO)) / r`.

Source's version: Baker, Gibbons and Murphy take `P_L < P_H < Q_L < Q_H`, so that the values
determine the labels and the bonus is paid when `(Q, P) = (Q_i, P_j)`, actions a vector with
`c(0) = q(0) = p(0) = 0`, `q` and `p` probabilities, and `a^SO` and `a^RE` the upstream party's
optimal actions under spot outsourcing and under the contract, and treat the strict cases
`S_SE > S_SO` (the asset is kept) and `S_SO > S_SE` (it is sold); the theorem holds without these
assumptions, for any values, functions and actions, and also when `S_SE = S_SO`, with either
ownership, and is stated here without them.

## Sources

- G. Baker, R. Gibbons and K. J. Murphy, *Relational contracts and the theory of the firm*, Quarterly Journal of Economics 117(1) (2002) 39–84; numbering of the authors' version, marked as forthcoming in the Quarterly Journal of Economics and dated June 2001 (the version read): Section II (the model), Section III.A–C (the governance structures, (2)–(5), the constraints (6)–(9)) and condition (10) with the sufficiency argument after it.
