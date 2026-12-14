# Kelly's proportional allocation mechanism

A divisible resource of capacity $C > 0$ is shared by users $i$ with admissible utilities $U_i$, where a utility is *admissible* when it satisfies Assumption 1 of Johari's chapter: on $[0, \infty)$ it is concave, strictly increasing and continuous, it is continuously differentiable on $(0, \infty)$, and its right derivative at $0$ is finite. Each user bids $w_i \ge 0$; the price is $\rho = \sum_j w_j / C$ and user $i$ receives $d_i = C w_i / \sum_j w_j$ (zero when all bids vanish), with payoff $U_i(d_i) - w_i$. Users are *price-taking* if they treat $\rho$ as fixed and *price-anticipating* if they account for their effect on $\rho$; a *social optimum* maximizes $\sum_i U_i(d_i)$ subject to $\sum_i d_i \le C$, $d \ge 0$.

## Depends on

- [Social welfare](../vickrey-clarke-groves-mechanisms/welfare.md)
- [Pure Nash equilibrium of a finite game](../../noncooperative-games/potential-games/is-pure-nash-2.md)

## Sources

- R. Johari, *The price of anarchy and the design of scalable resource allocation mechanisms*, in *Algorithmic Game Theory* (N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani, eds.), Cambridge University Press, 2007, Chapter 21; located through the author's version (<https://web.stanford.edu/~rjohari/pdf/Joh2007Efficiency.pdf>), which numbers its sections from 1: §1.1 (users sharing a resource of capacity $C > 0$, Assumption 1, the problem SYSTEM, and the proportional allocation mechanism with its price), §1.1.1 (price-taking users) and §1.1.2 (price-anticipating users).
- Frank P. Kelly, "Charging and Rate Control for Elastic Traffic", European Transactions on Telecommunications 8 (1997), pp. 33–37; corrected version at <https://www.statslab.cam.ac.uk/~frank/elastic.pdf>: §2 (a network of resources whose users have increasing, strictly concave and continuously differentiable utilities) and the revised Section 4 by R. Johari and F. Kelly appended to it (each user pays a charge per unit time and receives a rate proportional to it; the network sets the rates by proportional fairness per unit charge).
