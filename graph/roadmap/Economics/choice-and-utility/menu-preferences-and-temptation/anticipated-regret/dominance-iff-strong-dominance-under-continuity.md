# Under continuity, dominance is equivalent to strong dominance

*Setting.* $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference. A *regret preference* is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

The preference satisfies:

- *continuity* if for every menu $A$ the sets $\{B : B \succsim A\}$ and $\{B : A \succsim B\}$ are closed in the Hausdorff metric topology;
- *dominance* if $\{p\} \succsim \{q\}$ and $p \in A$ imply $A \succsim A \cup \{q\}$;
- *strong dominance* if, whenever every $q \in B$ has some $p \in A$ with $\{p\} \succsim \{q\}$, $A \succsim A \cup B$.

**Lemma.** If $\succsim$ is a weak order (complete and transitive) satisfying continuity, then it satisfies dominance if and only if it satisfies strong dominance.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites. Proof (Appendix C.1):

- Strong dominance implies dominance, taking $B = \{q\}$.
- For the converse, take a countable dense subset $\{q_1, q_2, \dots\}$ of $B$, which exists because $\Delta(Z)$ is separable, and set $B_n = \{q_1, \dots, q_n\}$.
- Dominance and transitivity give $A \succsim A \cup B_n$ for every $n$, by induction.
- $A \cup B_n \to A \cup B$ in the Hausdorff metric, and the lower contour set of $A$ is closed, so $A \succsim A \cup B$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix C.1, Axioms 10–11 and Lemma 11 with its proof (pp. 291–292). (not read; unverified)
