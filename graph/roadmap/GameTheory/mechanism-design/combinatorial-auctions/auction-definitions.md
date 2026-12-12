# Auction Definitions

For finite types of goods and bidders, this record specifies a single-minded auction's
operations and their laws. A bidder values an award at its true value if the award contains its true
request, and at zero otherwise. A winner receives its reported request; a loser receives nothing.
Exactness means that at every report profile distinct winners' requests are disjoint and losers pay
zero. Utility is the true value of the award minus the payment, so a winner whose report omits a
desired good has utility equal to minus its payment. At fixed other reports, the winning bids for a
request are the nonnegative bids with which the bidder wins. Strict-value monotonicity means a win
is preserved by a smaller or equal request at a strictly higher bid. The critical value is the
infimum of those bids when the winning set is nonempty, and is absent otherwise.
