# Kelly's proportional allocation mechanism

Let finitely many users $i$ share a divisible resource of capacity $C > 0$, user $i$ having a utility
$U_i : \mathbb{R} \to \mathbb{R}$ of the amount it receives. Each user bids $w_i \ge 0$. With total bid
$W = \sum_j w_j$, the price is $\rho = W / C$, and *Kelly's proportional allocation* gives user $i$ the amount

$$
d_i = \frac{C\, w_i}{W},
$$

which is $0$ when all bids vanish (division by $0$ gives $0$). User $i$'s payoff is $U_i(d_i) - w_i$.

An allocation $d$ is *feasible* when $d_i \ge 0$ for every user $i$ and $\sum_i d_i \le C$, and a *social optimum* is a
feasible allocation whose [social welfare](../vickrey-clarke-groves-mechanisms/welfare.md) $\sum_i U_i(d_i)$ is at
least that of every feasible allocation. A bid profile is a *price-taking equilibrium* when $\rho > 0$ and
$U_i(v / \rho) - v \le U_i(d_i) - w_i$ for every user $i$ and every $v \ge 0$: no user gains by changing its bid while
treating the price $\rho$ of the actual bids as fixed. It is a *price-anticipating equilibrium* when it is a
[pure Nash equilibrium](../../noncooperative-games/potential-games/is-pure-nash.md) of the game whose costs are the
negated payoffs: no user gains by changing only its own bid, the price and the allocation being those of the new bids.
A utility is *admissible* when it is concave, strictly increasing and differentiable on $[0, \infty)$, with a one-sided
derivative at $0$; admissibility is a separate condition, not part of the mechanism.

## Sources

- R. Johari, *The price of anarchy and the design of scalable resource allocation mechanisms*, in *Algorithmic Game Theory* (N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani, eds.), Cambridge University Press, 2007, Chapter 21; located through the author's version (<https://web.stanford.edu/~rjohari/pdf/Joh2007Efficiency.pdf>), which numbers its sections from 1: §1.1 (users sharing a resource of capacity $C > 0$, Assumption 1, the problem SYSTEM, and the proportional allocation mechanism with its price), §1.1.1 (price-taking users) and §1.1.2 (price-anticipating users).
- Frank P. Kelly, "Charging and Rate Control for Elastic Traffic", European Transactions on Telecommunications 8 (1997), pp. 33–37; corrected version at <https://www.statslab.cam.ac.uk/~frank/elastic.pdf>: §2 (a network of resources whose users have increasing, strictly concave and continuously differentiable utilities) and the revised Section 4 by R. Johari and F. Kelly appended to it (each user pays a charge per unit time and receives a rate proportional to it; the network sets the rates by proportional fairness per unit charge).
