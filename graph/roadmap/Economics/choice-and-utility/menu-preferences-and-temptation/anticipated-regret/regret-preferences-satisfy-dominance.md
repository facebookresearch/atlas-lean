# Regret preferences satisfy dominance

_Setting._ $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference, i.e. $A \succsim B$ iff $V(A) \ge V(B)$ for all menus $A$ and $B$. A _regret preference_ is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

The preference satisfies _dominance_ if, for lotteries $p, q \in \Delta(Z)$ and a menu $A$ with $p \in A$, $\{p\} \succsim \{q\}$ implies $A \succsim A \cup \{q\}$.

**Lemma.** Every regret preference satisfies dominance.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites. Write

$$V(A) = \max_{p \in A} (1+K)\, v(p) - K \int_{\mathcal U} \max_{q \in A} u(q)\, \mu(du).$$

If $p \in A$ and $v(p) \ge v(q)$, adding $q$ leaves the first term unchanged, and the second term can only grow. So $V(A \cup \{q\}) \le V(A)$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.1, Lemma 2 and its proof (equation (4) is the rearranged representation used). (not read; unverified)
