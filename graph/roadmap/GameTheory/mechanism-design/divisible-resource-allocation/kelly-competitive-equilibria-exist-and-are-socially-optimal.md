# Kelly competitive equilibria exist and are socially optimal

Suppose at least one user shares the resource and every user's utility is admissible. Then a price-taking competitive equilibrium exists, and every price-taking competitive equilibrium induces a socially optimal allocation. When the utilities are strictly concave, the socially optimal allocation is unique.

Here a utility is *admissible* when it satisfies Assumption 1 of Johari's chapter (p. 545): on $[0, \infty)$ it is concave, strictly increasing and continuous, it is continuously differentiable on $(0, \infty)$, and its right derivative at $0$ is finite.

## Depends on

- [Kelly's proportional allocation mechanism](kellys-proportional-allocation-mechanism.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../Analysis/convex-analysis-and-variations/karush-kuhn-tucker-inequality.md)

## Sources

- Ramesh Johari, "The Price of Anarchy and the Design of Scalable Resource Allocation Mechanisms", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 21: §21.2, pp. 544–545 (users sharing a resource of capacity $C > 0$, Assumption 1, the problem SYSTEM (21.1)–(21.3), and the uniqueness of its solution for strictly concave utilities, p. 545) and §21.2.1, p. 546 (competitive equilibrium (21.5)–(21.7) and Theorem 21.1, with its Lagrangian proof on pp. 546–547).
- Frank P. Kelly, "Charging and Rate Control for Elastic Traffic", European Transactions on Telecommunications 8 (1997), pp. 33–37; corrected version at <https://www.statslab.cam.ac.uk/~frank/elastic.pdf>: §2 (a network of resources whose users have increasing, strictly concave and continuously differentiable utilities) and the revised Section 4 by R. Johari and F. Kelly appended to it (Theorem 2: in such a network, an equilibrium of users' charges, prices per unit share and proportionally fair rates exists, and at it the rates solve the system problem).
