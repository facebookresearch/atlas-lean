# Singleton nontriviality holds exactly when the commitment utility is nonzero

*Setting.* $Z$ is a finite set of prizes, $\Delta(Z)$ is the set of probability vectors $p \in \mathbb R^Z$ (with $p_z \ge 0$ and $\sum_z p_z = 1$), menus are the nonempty closed subsets of $\Delta(Z)$, $u(p) = \sum_z u_z p_z$ for $u \in \mathbb R^Z$ and $p \in \Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference, i.e. $A \succsim B$ iff $V(A) \ge V(B)$ for all menus $A$ and $B$. For a regret representation $(\mu, K)$ put

$$v(z) = \int_{\mathcal U} u_z\, \mu(du) \qquad (z \in Z),$$

and let $\|v\|$ be the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

The preference satisfies *singleton nontriviality* if $\{p\} \succsim \{q\}$ but not $\{q\} \succsim \{p\}$ for some $p, q \in \Delta(Z)$.

**Lemma.** Let $(\mu, K)$ be a regret representation of $\succsim$. Then $\|v\| \ne 0$ if and only if $\succsim$ satisfies singleton nontriviality, and in that case $v/\|v\| \in \mathcal U$.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.2, Lemma 4, equation (8), and Appendix C.2 (pp. 296–297). (not read; unverified)
