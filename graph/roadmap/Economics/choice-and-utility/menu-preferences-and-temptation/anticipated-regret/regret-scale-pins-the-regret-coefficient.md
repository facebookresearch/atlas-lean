# The regret scale pins down the regret coefficient

*Setting.* $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference. A *regret preference* is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

For a regret representation $(\mu, K)$ write $v(p) = \int_{\mathcal U} u(p)\, \mu(du)$ (identified with the vector $v = \int u\, \mu(du) \in \mathbb R^Z$, with Euclidean norm $\|v\|$) and

$$r(A) = K\big[\int_{\mathcal U} \max_{p \in A} u(p)\, \mu(du) - \max_{p \in A} v(p)\big].$$

**Lemma.** Let $(\mu, K)$ and $(\mu', K')$ be regret representations of the same preference, and suppose $r' = \alpha r$ for some $\alpha > 0$. Then $K'(1 - \|v'\|) = \alpha K (1 - \|v\|)$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Singleton nontriviality holds exactly when the commitment utility is nonzero](singleton-nontriviality-iff-nonzero-commitment-utility.md)

Proof (Appendix C.3).

- Let $p^*$ be the uniform lottery and $C = \{p \in \Delta(Z) : \|p - p^*\| \le \varepsilon\}$ with $0 < \varepsilon < 1/|Z|$.
- Every $u \in \mathcal U$ has $\max_{p \in C} u(p) = \varepsilon$. Indeed $u(p^*) = 0$ and Cauchy–Schwarz give $\le \varepsilon$, and $p = p^* + \varepsilon u \in C$ attains it.
- Hence $r(C) = K[\varepsilon - \max_C v]$. If $v = 0$ this is $K\varepsilon(1 - \|v\|)$. If $v \neq 0$, then $v/\|v\| \in \mathcal U$, so $\max_C v = \varepsilon \|v\|$.
- The same holds for $(\mu', K')$, and $r'(C) = \alpha r(C)$ gives the claim.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix C.3, Lemma 16 and its proof (p. 297), using Lemma 6.3 (p. 289). (not read; unverified)
