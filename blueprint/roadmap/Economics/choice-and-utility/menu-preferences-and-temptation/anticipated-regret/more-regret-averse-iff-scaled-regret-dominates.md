# More regret averse if and only if regret is larger at a common scale

*Setting.* $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference. A *regret preference* is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

A regret preference $\succsim_1$ is *more regret averse* than a regret preference $\succsim_2$ if, for every menu $A$ and lottery $p$, $\{p\} \succ_2 A$ implies $\{p\} \succ_1 A$. The preference satisfies *singleton nontriviality* if $\{p\} \succ \{q\}$ for some lotteries $p, q$.

**Theorem.** Let $\succsim_1$ and $\succsim_2$ be regret preferences that satisfy singleton nontriviality, with regret representations $(\mu_1, K_1)$ and $(\mu_2, K_2)$ inducing $(v_1, r_1)$ and $(v_2, r_2)$. Then $\succsim_1$ is more regret averse than $\succsim_2$ if and only if there is $\alpha > 0$ with $v_2 = \alpha v_1$ and $r_2(A) \le \alpha\, r_1(A)$ for every menu $A$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Ordinally equivalent affine functionals are positive affine transforms](ordinally-equivalent-affine-functionals.md)
- [Support functions of menus](support-functions-of-menus.md)

The source's proof (Appendix C.5):

- (1 ⇒ 2): more regret aversion makes $v_2$ ordinally follow $v_1$, so $v_2 = \alpha v_1 + \beta$. Then $\beta = 0$ because coordinates sum to $0$, and $\alpha > 0$ by singleton nontriviality.
- Given a menu $A$, the source (p. 303) picks $p, q$ with $\{p\} \succ_1 \{q\}$ and $\hat p = \tfrac12 p + \tfrac12 q$. Mixture-linearity of $V_1$ gives

    $$V_1(\lambda A + (1-\lambda)\{\hat p\}) = \lambda V_1(A) + (1-\lambda) v_1(\hat p),$$

    strictly between $v_1(q)$ and $v_1(p)$ for small $\lambda > 0$. Affinity of $v_1$ then gives $\bar\lambda$ with $\lambda A + (1-\lambda)\{\hat p\} \sim_1 \{\bar p\}$, $\bar p = \bar\lambda p + (1-\bar\lambda) q$. The source uses independence and continuity at these two steps; this route avoids continuity. Comparing the two value functions gives $V_2(A) \ge \alpha V_1(A)$, so $r_2 \le \alpha r_1$.

- (2 ⇒ 1) is a one-line computation.
- The step uses that a regret value function is mixture-linear in menus. This follows from the mixture identity for support functions, applied to $\int \sigma_A\, d\mu$ and, with the same one-line argument, to $\max_A v$, since $V(A) = (1+K)\max_A v - K\int \sigma_A\, d\mu$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.3 (Definition 4, Theorem 6) and Appendix C.5.
