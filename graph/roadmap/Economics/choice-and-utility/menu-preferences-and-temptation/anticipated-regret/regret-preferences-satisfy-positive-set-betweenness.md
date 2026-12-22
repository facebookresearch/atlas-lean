# Regret preferences satisfy positive set betweenness

*Setting.* $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference. A *regret preference* is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

The preference satisfies *positive set betweenness* if $A \succsim B$ implies $A \succsim A \cup B$.

**Lemma.** Every regret preference satisfies positive set betweenness.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Under continuity, dominance is equivalent to strong dominance](dominance-iff-strong-dominance-under-continuity.md)
- [Regret preferences satisfy dominance](regret-preferences-satisfy-dominance.md)
- [Strong continuity with weak order and independence implies Hausdorff continuity](strong-continuity-implies-hausdorff-continuity.md)

The source's proof (Appendix C.6) uses that regret preferences satisfy strong dominance, which it obtains from its Lemma 10 (continuity, the [Hausdorff continuity page](strong-continuity-implies-hausdorff-continuity.md)) and Lemma 11 (the dominance/strong-dominance page).

Given strong dominance:

- If $A \cup B \succ A$, some $p \in B$ is strictly better as a singleton than every $q \in A$, so $B \succsim A \cup B$.
- Hence $A \succsim A \cup B$ or $B \succsim A \cup B$, and $A \succsim B$ gives $A \succsim A \cup B$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 4.2, Lemma 5, and Appendix C.6 (p. 304). (not read; unverified)
