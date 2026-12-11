# Matcher proposal on a new row

Filter the earlier rows and the current row to their
strictly positive bidders in increasing index order, and pass those lists to `OnlineMatcher.choose`.
Discard a proposal that is not a positive bidder for the current row. The remaining proposal is
not yet a budget-checked assignment.
