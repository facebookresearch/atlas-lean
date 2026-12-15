# More regret prone if and only if the subjective state supports are nested

*Setting.* $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference. A *regret preference* is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

For a regret preference $\succsim$, a menu $A$ *dominates* a menu $B$ if for every $q \in B$ some $p \in A$ has $\{p\} \succsim \{q\}$. A regret preference $\succsim_1$ is *more regret prone* than a regret preference $\succsim_2$ if, for all menus $A, B$ such that $A$ dominates $B$ with respect to both $\succsim_1$ and $\succsim_2$, $A \succ_2 A \cup B$ implies $A \succ_1 A \cup B$. The preference has *nontrivial regret* if some menus $A \subset B$ have $A \succ B$ (a violation of monotonicity), and satisfies *singleton nontriviality* if $\{p\} \succ \{q\}$ for some lotteries $p, q$. $\operatorname{supp}(\mu)$ is the support of $\mu$: the smallest closed set of full measure.

**Theorem.** Suppose $(\mu_1, K_1)$ and $(\mu_2, K_2)$ represent the nontrivial regret preferences $\succsim_1$ and $\succsim_2$, both satisfying singleton nontriviality, with induced $v_1$ and $v_2$. Then $\succsim_1$ is more regret prone than $\succsim_2$ if and only if

$$\operatorname{supp}(\mu_2) \subseteq \operatorname{supp}(\mu_1) \cup \{v_1/\|v_1\|\} \cup \{v_2/\|v_2\|\}.$$

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Singleton nontriviality holds exactly when the commitment utility is nonzero](singleton-nontriviality-iff-nonzero-commitment-utility.md)
- [Support functions of menus](support-functions-of-menus.md)
- [Differences of support functions are dense](differences-of-support-functions-are-dense.md)

The source's proof (Appendix C.4):

- "If": a state in $\operatorname{supp}(\mu_2)$ that gains from adding $B$ has a neighbourhood of gaining states. By (10) it lies in $\operatorname{supp}(\mu_1)$, so $\mu_1$ gives that neighbourhood positive mass, and $K_1 > 0$ gives $A \succ_1 A \cup B$.
- "Only if": take $\bar u$ outside the right side of (10) and an open neighbourhood $E$ of $\bar u$ with $\mu_1(E) = 0 < \mu_2(E)$. Approximate a continuous bump on $E$ by some $g = s(\sigma_B - \sigma_A)$ in the dense class, and use $\sigma_{A \cup B} - \sigma_A = \max(\sigma_B - \sigma_A, 0)$. The source cites the density from the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007), Lemma 10; here it is the density page.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.3 (dominance of menus, Definition 3, Theorem 5) and Appendix C.4. (not read; unverified)
