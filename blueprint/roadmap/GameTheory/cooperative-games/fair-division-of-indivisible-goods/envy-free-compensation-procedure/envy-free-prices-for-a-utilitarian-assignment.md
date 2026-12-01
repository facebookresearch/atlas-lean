# Envy-free prices for a utilitarian assignment

In the model of fair division with money, let $(B_1, \dots, B_n)$ be a utilitarian assignment. Then there are contributions $(c_1, \dots, c_n)$ with $\sum_i c_i = C$ that are envy-free for $(B_1, \dots, B_n)$. If moreover $(B_1, \dots, B_n)$ satisfies the qualification condition, the contributions can be chosen with $c_i \le b_i(B_i)$ for every player $i$.

The source obtains such contributions from its compensation procedure: start from $c_i = b_i(B_i)$, which collects the maximal bid sum $M = \sum_i b_i(B_i)$; within at most $n - 1$ rounds of discounts the contributions become envy-free; under the qualification condition the discounts total at most $M - C$; and any remaining surplus (or, without the condition, any shortfall) is shared equally, which keeps envy-freeness and makes the contributions sum to $C$.

## Depends on

- [Fair division with money and envy-free pricing](fair-division-with-money.md)

## Proof depends on

None beyond the statement prerequisites; the source's proof (Section 4, Lemmas 1–4 and Theorems 1, 2 and 4, with Step 5 of the procedure in Section 3) argues directly from the maximality of the bid sum and an acyclicity argument on the envy graph.

## Sources

- C.-J. Haake, M. G. Raith and F. E. Su, "Bidding for envy-freeness: A procedural approach to n-player fair-division problems", *Social Choice and Welfare* 19 (2002), 723–749, <https://doi.org/10.1007/s003550100149>. Sections 3 and 4.
