# The AdWords primal as an inequality-form linear program

Index one variable per
query–bidder pair by `finProdFinEquiv`, in query-major order. The objective coefficient is
that pair's bid. Constraints are the bidder rows (bounded by their budgets), followed by the
query rows (bounded by one), with indices given by `finSumFinEquiv`. Empty index types are
allowed. The program maximizes its objective over nonnegative vectors satisfying these rows.

## Sources

- Sébastien Lahaie, David M. Pennock, Amin Saberi and Rakesh V. Vohra, *Sponsored Search Auctions*, in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), pp. 699–716, §28.4.1, equation (28.11) (not read; unverified), for the fractional relaxation; one row per arrival, with capacity one, is this definition's convention.
