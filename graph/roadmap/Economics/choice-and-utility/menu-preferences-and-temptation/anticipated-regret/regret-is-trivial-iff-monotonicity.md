# Regret vanishes exactly under monotonicity

*Setting.* $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference. A *regret preference* is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

The preference satisfies *monotonicity* if $A \subseteq B$ implies $B \succsim A$.

**Lemma.** Let $\succsim$ be a regret preference with regret representation $(\mu, K)$. Then $r(A) = 0$ for every menu $A$ if and only if $\succsim$ satisfies monotonicity.

## Depends on

- [Characterization of regret representations](regret-representation-theorem.md)

## Proof depends on

None beyond the statement prerequisites. If $r \equiv 0$, then $V(A) = \max_{p \in A} v(p)$ is monotone in $A$. If $r(A) > 0$, then for $\bar p \in \arg\max_{p \in A} v(p)$ we get $V(\{\bar p\}) = v(\bar p) > V(A)$, although $\{\bar p\} \subseteq A$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.2, Lemma 3 and its proof (Axiom 5). (not read; unverified)
