# Kelly competitive equilibria exist and are socially optimal

Suppose at least one user shares the resource and every user's utility is admissible. Then a price-taking competitive equilibrium exists, and every price-taking competitive equilibrium induces a socially optimal allocation. When the utilities are strictly concave, the socially optimal allocation is unique.

Here a utility is *admissible* when it satisfies Assumption 1 of Johari's chapter: on $[0, \infty)$ it is concave, strictly increasing and continuous, it is continuously differentiable on $(0, \infty)$, and its right derivative at $0$ is finite.

## Depends on

- [Kelly's proportional allocation mechanism](kellys-proportional-allocation-mechanism.md)

## Proof depends on

- [Social optimality of a price-taking allocation](is-social-optimum-of-is-price-taking-equ.md)

## Informally uses

- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/karush-kuhn-tucker-inequality.md): Johari's proof of Theorem 1.1 uses Lagrangian optimality conditions.

## Sources

- R. Johari, *The price of anarchy and the design of scalable resource allocation mechanisms*, in *Algorithmic Game Theory* (N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani, eds.), Cambridge University Press, 2007, Chapter 21; located through the author's version (<https://web.stanford.edu/~rjohari/pdf/Joh2007Efficiency.pdf>), which numbers its sections from 1: §1.1 (users sharing a resource of capacity $C > 0$, Assumption 1, the problem SYSTEM, and the uniqueness of its solution for strictly concave utilities) and §1.1.1 (competitive equilibrium and Theorem 1.1, with its Lagrangian proof).
- Frank P. Kelly, "Charging and Rate Control for Elastic Traffic", European Transactions on Telecommunications 8 (1997), pp. 33–37; corrected version at <https://www.statslab.cam.ac.uk/~frank/elastic.pdf>: §2 (a network of resources whose users have increasing, strictly concave and continuously differentiable utilities) and the revised Section 4 by R. Johari and F. Kelly appended to it (Theorem 2: in such a network, an equilibrium of users' charges, prices per unit share and rates that are proportionally fair per unit charge exists, and at it the rates solve the system problem).
