# Bulow–Klemperer against the common-reserve auction

Let values be i.i.d. with a density
`f` that is continuous and positive on `[0, h]`, `h > 0`, with `∫_0^h f = 1`, and let the virtual
value `φ` be nondecreasing on `[0, h]`. If the reserve `r` satisfies `φ t ≤ 0` for `t ∈ [0, h]`
with `t ≤ r` and `0 ≤ φ t` for `t ∈ [0, h]` with `r < t`, the expected revenue of the
second-price auction with reserve `r` (`SingleItemReserveAuction.reservePay`) with `n` bidders is
at most the expected revenue of the no-reserve Vickrey auction with `n + 1` bidders.
