# Settle one query

A missing proposal, or one that exceeds the proposed bidder's remaining
budget in all-or-nothing mode, appends `none` without changing money balances. Otherwise append
the chosen bidder and move the smaller of the bid and remaining budget from that bidder's
balance to revenue. When the bid fits this is the full bid. There is no fallback to another bidder.
This operation is intended for nonnegative bid rows and remaining budgets.
