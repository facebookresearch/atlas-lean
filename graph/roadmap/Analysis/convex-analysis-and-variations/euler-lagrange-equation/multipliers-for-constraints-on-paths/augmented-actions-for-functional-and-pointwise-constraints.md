# Augmented actions for functional and pointwise constraints

Fix $a<b$ and two endpoint values. For smooth trial paths $u:[a,b]\to\mathbb R^m$ with those endpoints, let $S[u]=\int_a^b L(u(t),\dot u(t),t)\,dt$, with $L$ smooth. Let $\Psi_1,\ldots,\Psi_s$ be real-valued functionals on these paths. To impose $\Psi_j[u]=0$, assign one real number $c_j$ to each functional and define

$$S_c[u]=S[u]-\sum_{j=1}^s c_j\Psi_j[u].$$

For smooth position constraints $F_j(u(t),t)=0$ at each time, choose smooth functions $\lambda_j:[a,b]\to\mathbb R$ and define

$$S_{\lambda}[u]=\int_a^b\left[L(u(t),\dot u(t),t)-\sum_{j=1}^s\lambda_j(t)F_j(u(t),t)\right]dt.$$

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=314), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§10.2.3–10.2.4, (10.2.12)–(10.2.14) and the augmented integral in Example 10.2.3, pp. 304–305. For the smooth-path setting of the action see §10.1.2, (10.1.4) and Assumption 10.1.1, pp. 296–297.
