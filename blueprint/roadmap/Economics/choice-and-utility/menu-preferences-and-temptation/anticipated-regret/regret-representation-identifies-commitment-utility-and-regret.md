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

Proof, written here. It replaces the source's appeal to the mixture space theorem (footnote 9).

- If $|Z| = 1$, then $\mathcal U$ is empty and no regret representation exists, so assume $|Z| \ge 2$.
- *Only if.* By the additive-EU lemma, $V(A) = \int \sigma_A\, d\nu$ and $V'(A) = \int \sigma_A\, d\nu'$ for finite signed measures $\nu, \nu'$. Here $\sigma_A(u) = \max_{p \in A} u(p)$, and $\sigma_A = \sigma_{\operatorname{conv} A}$.
- On the convex set

    $$\Sigma = \{\sigma_A : A \text{ a closed convex menu}\} \subseteq C(\mathcal U)$$

    (convex by the mixture identity), $F(\sigma) = \int \sigma\, d\nu$ and $F'(\sigma) = \int \sigma\, d\nu'$ are affine and induce the same weak order. The affine-functional lemma gives $F' = \alpha F + \beta$ with $\alpha \ge 0$.

- If $\alpha = 0$, then $F'$ is constant, so the preference is trivial and $F$ is constant too. Then $V = V' = V(\{p^*\}) = 0$ because $\sigma_{\{p^*\}} = 0$, and $\alpha = 1$, $\beta = 0$ also works. So take $\alpha > 0$.
- Evaluating at $\{p^*\}$ gives $\beta = 0$. Then $V' = \alpha V$ on all menus (using $\sigma_A = \sigma_{\operatorname{conv} A}$), so $v'(p) = V'(\{p\}) = \alpha v(p)$ and $r' = \max v' - V' = \alpha r$.
- *If.* $V' = \max v' - r' = \alpha V$ with $\alpha > 0$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.2 (equations (6)–(7), Theorem 3 and its proof, footnotes 9–10).
