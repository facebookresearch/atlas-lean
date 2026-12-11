# Upper bound over arbitrary carriers on `(a, b)`

Assume `0 ≤ a < b`, `g` continuous on
`[a, b]` and positive at every point of `[a, b]`, `∫_a^b g = 1`, and a nondecreasing virtual value
on `[a, b]`. Let `S i` be any sets of full measure for bidder `i`'s law; they need not contain `a`
or `b`. Let `(p, x)` be `IsSupportAdmissible` on them: incentive constraints for true types and
reports in `S i`, and interim IR on `S i`. Then the expected total payment is at most that of the
virtual-score auction `optimalPayIcc` on `[a, b]`.

For each bidder the interim menu on `S i` is extended to the whole line by its envelope
(`SupportEnvelope`). The extension is incentive compatible on `[a, b]` and agrees with the interim
rules on `S i`, hence almost surely. Its utility at the lowest type `a` is the menu utility, `≥ 0`
whether or not `a ∈ S i`. Myerson's identity on `[a, b]` (`integral_payment_mul_density`, which
subtracts that utility) then bounds each bidder's expected payment by its expected virtual surplus.
Only the joint integrability of payments is used, through Fubini; the report-slice condition of the
class is not needed.
