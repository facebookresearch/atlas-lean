# Founder's choice between family and professional management

On a date-0 offer the
founder retains `α ∈ [0, 1]` and sells `1 - α` at fair value to dispersed risk-neutral investors.
`none` keeps management in the family; `some w` hires a professional with wage `w * vM` and
no shares, with `w ≥ 0`. Professional revenue `vM` and the monitoring cost coefficient `k`
are positive. `vF` is family revenue, `B` is the family's amenity, and `c` is the manager's
outside utility net of his amenity. The family's outside option is normalized to zero. Assume
`vM - c > vF`, `vM / k + c / vM < 1`,
and a legal diversion cap `cap ∈ [0, 1]` (a smaller cap gives stronger protection).

At date 3, `φ ∈ [0, cap]` is the gross fraction diverted. For a family outcome, require `0 < vF`
so that the family's retained dividends plus private benefits increase with `φ` when `α < 1`.
With no date-1 acceptance or date-2 monitoring (`m = 0`), the family diverts at the cap if `α < 1`
and can choose any eligible `φ` if `α = 1`. Its welfare is
`V = α * (1 - φ) * vF + φ * vF + (1 - α) * (1 - φ) * vF + B`:
retained dividends, private benefits, sale proceeds and the family amenity, respectively.
For `some w`, the professional chooses `φ = cap`, monitoring is `m = min cap (α * vM / k)`,
and participation requires `c ≤ (w + φ - m) * vM`, including equality. The founder's
welfare is `V = α * (1 - w - φ + m) * vM + (1 - α) * (1 - w - φ + m) * vM - k * m ^ 2 / 2`:
retained dividends plus sale proceeds, net of monitoring cost, with no family amenity or
private benefits. No date-0 optimum is asserted.

See Burkart, Panunzi and Shleifer, *Family Firms* (2003), §I (Figure 1 and Assumption 1) and
§II.A–B (Lemma 1, participation, monitoring and Assumption 2), accepted manuscript.
