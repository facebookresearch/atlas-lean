# A regret preference identifies commitment utility and regret up to a common scale

*Setting.* $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference. A *regret preference* is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

**Theorem.** Two regret representations $(\mu, K)$ and $(\mu', K')$, with induced $(v, r)$ and $(v', r')$, represent the same preference if and only if there is $\alpha > 0$ with $v' = \alpha v$ and $r' = \alpha r$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Every regret representation is an additive expected-utility representation](regret-representation-is-additive-eu.md)
- [Support functions of menus](support-functions-of-menus.md)
- [Ordinally equivalent affine functionals are positive affine transforms](ordinally-equivalent-affine-functionals.md)

The source's proof (Section 3.2, Theorem 3, footnotes 9–10) appeals to the mixture space theorem to conclude that two regret representations of the same preference are positive affine transforms of one another, $V' = \alpha V + \beta$ with $\alpha > 0$, evaluates at the uniform lottery to get $\beta = 0$, and reads off $v' = \alpha v$ on singletons and $r' = \alpha r$ from $V(A) = \max_{p \in A} v(p) - r(A)$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.2 (equations (6)–(7), Theorem 3 and its proof, footnotes 9–10).
