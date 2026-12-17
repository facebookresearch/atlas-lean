# Value and all optimal dates of a periodic exit right

Write $C$ for the discounted
sum of one full cycle's rewards, $W=C/(1-b^n)$ for the value of never exiting, and $H$ for
the largest exit payoff among first-cycle dates. The best achievable payoff is $\max(W,H)$.
A finite date is optimal exactly when its first-cycle counterpart attains $H$, $W≤H$, and
either no complete cycle has elapsed or $W=H$. In particular, if $W>H$ every finite exit
is strictly worse than never exiting, even when its payoff approaches $W$ as the number of
cycles grows. The outside payments and rewards may be negative or tied.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, §6.4.1, p. 130, treats discounted play. The periodic exit value and the equality cases for delayed exits are proved here.
