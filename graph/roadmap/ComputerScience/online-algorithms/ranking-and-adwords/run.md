# Run a deterministic AdWords policy

Fix a spending mode and the initial budgets (positive
on a valid instance). For each bid row in the finite list, `A` sees the whole prefix through that
row and proposes one bidder or none. Settle the proposal before seeing the next row; neither later
bids nor later proposals change an earlier assignment. With no rows the initial budgets are
unchanged, revenue is zero and there are no assignments.

## Sources

- Aranyak Mehta, Amin Saberi, Umesh Vazirani and Vijay Vazirani, *AdWords and generalized online matching*, Journal of the ACM 54(5), Article 22 (2007), §1 (read in the authors' copy, https://people.eecs.berkeley.edu/~vazirani/pubs/adwords.pdf), for queries arriving online, each assigned to a bidder, with the total revenue as the objective and the budgets respected; the two spending modes and the option of leaving a query unassigned are this definition's conventions.
