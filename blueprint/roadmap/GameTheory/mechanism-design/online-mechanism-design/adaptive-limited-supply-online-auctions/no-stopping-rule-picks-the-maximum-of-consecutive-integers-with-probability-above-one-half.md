# No stopping rule picks the maximum of consecutive integers with probability above one half

For a positive integer $n$ and $\varepsilon > 0$, let $N = (10/\varepsilon) n$, draw $u$ uniformly from $\{n, n + 1, \dots, N\}$ and let $S = \{u - n, \dots, u\}$. If the elements of $S$ are presented in uniformly random order to any online stopping rule, which may use the numerical values seen so far, then the rule stops on $\max S$ with probability less than $1/2 + \varepsilon/10$.

## Proof sketch

The current lowest and highest values seen determine the posterior on $u$. While their gap is below $n$ and both are away from the ends of $\{0, \dots, N\}$, the current maximum is $u$ with probability at most $1/2$, and the next value outside the current range is equally likely to complete the set from above (a win) or from below (a loss); downward induction on the gap bounds the success probability by $1/2$ from any such state. The first value lies away from the ends with probability more than $1 - \varepsilon/5$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mohammad T. Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive Limited-Supply Online Auctions", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 71–80, doi:10.1145/988772.988784, Section 5.2, Proposition 11 and Lemmas 12–14 with their proofs (pp. 75–76).
