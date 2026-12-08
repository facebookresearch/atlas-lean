# Anonymous reserves fail beyond a single item

In a downward-closed environment whose largest feasible set is $S = \{1, \dots, k\}$, give bidder $i \in S$ the deterministic value $1/i$ and every other bidder value $0$. Then VCG with the bidder-specific reserves $r_i = 1/i$ earns $\sum_{i=1}^k 1/i$, while VCG with any common reserve $r$ earns at most $1$, giving a ratio of at least $\sum_{i=1}^k 1/i$. These deterministic values lie outside the density hypotheses of the [anonymous-reserve result](vickrey-with-an-anonymous-reserve-4-approximates-the-optimal-single-item-revenue.md).

## Proof sketch

Every subset of $S$ is feasible and the other bidders have value $0$, so every bidder of $S$ meeting its reserve wins, and the competition term of its VCG payment is $0$ (removing it leaves the other winners feasible). With reserves $r_i = 1/i$ every bidder of $S$ wins and pays $1/i$. With a common reserve $r > 0$ the winners are the $\lfloor 1/r \rfloor$ bidders with $1/i \ge r$ (at most $k$), each paying $r$, for a total of at most $r \lfloor 1/r \rfloor \le 1$; with $r = 0$ the revenue is $0$.

## Depends on

- [Vickrey with an anonymous reserve 4-approximates the optimal single-item revenue](vickrey-with-an-anonymous-reserve-4-approximates-the-optimal-single-item-revenue.md)
- [Single-parameter environments and VCG with reserves](../vcg-with-monopoly-reserves/single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [VCG with reserves is truthful with threshold payments](../vcg-with-monopoly-reserves/vcg-with-reserves-is-truthful-with-threshold-payments.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 5, Example 5.4.
