# Regret preferences satisfy dominance

_Setting._ $Z$ is a finite set of prizes, $\Delta(Z)$ is the set of probability vectors $p \in \mathbb R^Z$ (with $p_z \ge 0$ and $\sum_z p_z = 1$), menus are the nonempty closed subsets of $\Delta(Z)$, $u(p) = \sum_z u_z p_z$ for $u \in \mathbb R^Z$ and $p \in \Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference, i.e. $A \succsim B$ iff $V(A) \ge V(B)$ for all menus $A$ and $B$. A _regret preference_ is one with a regret representation.

The preference satisfies _dominance_ if, for lotteries $p, q \in \Delta(Z)$ and a menu $A$ with $p \in A$, $\{p\} \succsim \{q\}$ implies $A \succsim A \cup \{q\}$.

**Lemma.** Every regret preference satisfies dominance.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.1, Lemma 2 and its proof (equation (4) is the rearranged representation used). (not read; unverified)
