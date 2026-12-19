# Nontrivial regret forces the commitment utility to have norm below one

*Setting.* $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference, in the sense that $A \succ B$ holds exactly when $V(A) > V(B)$ for all nonempty closed menus $A, B$. The maxima over a menu are suprema; attainment is not asserted. A *regret preference* is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

For a regret representation $(\mu, K)$ write $v(p) = \int_{\mathcal U} u(p)\, \mu(du)$ (identified with the vector $v = \int u\, \mu(du) \in \mathbb R^Z$, with Euclidean norm $\|v\|$) and

$$r(A) = K\big[\int_{\mathcal U} \max_{p \in A} u(p)\, \mu(du) - \max_{p \in A} v(p)\big].$$

The preference has *nontrivial regret* if some menus $A \subset B$ have $A \succ B$ (a violation of monotonicity).

**Lemma.** If $(\mu, K)$ represents a preference with nontrivial regret, then $\|v\| < 1$.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites. Proof (Appendix C.3):

- If $v \neq 0$, Cauchy–Schwarz gives $\|v\| = \int (v/\|v\|) \cdot u\, \mu(du) \le 1$, with equality only if $\mu$ is the point mass at $v/\|v\|$.
- A point-mass $\mu$ makes $r \equiv 0$, since then $\int \max_A u\, d\mu = \max_A v$. So $V(A) = \max_A v$ is monotone in $A$, and no $A \subset B$ has $A \succ B$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix C.3, Lemma 17 and its proof (p. 297). (not read; unverified)
