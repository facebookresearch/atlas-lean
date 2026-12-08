# Anonymous Receipt eq ite

For a common price `p ≥ 0`, `anonymousReceipt p b = if p ≤ highestBid b then p else 0`.
For `p > 0` the price sells exactly when some bid reaches it. At `p = 0` both sides are `0`
whatever the bids: `0 ≤ highestBid b` always holds because the highest bid is clamped at `0`,
so the identity does not say that the price sells.
