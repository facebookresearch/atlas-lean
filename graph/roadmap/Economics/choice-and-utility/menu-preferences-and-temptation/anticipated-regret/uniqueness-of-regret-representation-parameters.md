# Uniqueness of the parameters of a regret representation

*Setting.* $Z$ is a finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference. A *regret preference* is one with a regret representation. For a regret representation $(\mu, K)$ put

$$v(p) = \int_{\mathcal U} u(p)\, \mu(du), \qquad r(A) = \min_{p \in A} \int_{\mathcal U} K\big(\max_{q \in A} u(q) - u(p)\big)\, \mu(du),$$

so that $V(A) = \max_{p \in A} v(p) - r(A)$; $\|v\|$ is the Euclidean norm of $v$ as a vector in $\mathbb R^Z$.

A regret preference $\succsim$ is *nontrivial* if there are menus $A \subset B$ with $A \succ B$. It satisfies *singleton nontriviality* if $\{p\} \succ \{q\}$ for some lotteries $p, q$. Write $\delta_{w}$ for the Dirac probability measure at $w \in \mathcal U$.

**Theorem.** Let $(\mu, K)$ represent a nontrivial regret preference $\succsim$, and let $\mu'$ be a Borel probability measure on $\mathcal U$ and $K' \ge 0$.

1. If $\succsim$ satisfies singleton nontriviality, then $0 < \|v\| < 1$, $v/\|v\| \in \mathcal U$, and $(\mu', K')$ represents $\succsim$ if and only if there is $\alpha$ with $0 < \alpha < 1/(1 - \|v\|)$ such that

    $$\mu' = \alpha \mu + (1-\alpha)\, \delta_{v/\|v\|}, \qquad K' = \Big(1 + \frac{1-\alpha}{\alpha \|v\|}\Big) K.$$

2. If $\succsim$ violates singleton nontriviality, then $(\mu', K')$ represents $\succsim$ if and only if $\mu' = \mu$ and $K' > 0$.

## Depends on

- [Characterization of regret representations](regret-representation-theorem.md)

## Proof depends on

- [A regret preference identifies commitment utility and regret up to a common scale](regret-representation-identifies-commitment-utility-and-regret.md)
- [Singleton nontriviality holds exactly when the commitment utility is nonzero](singleton-nontriviality-iff-nonzero-commitment-utility.md)
- [The regret scale pins down the regret coefficient](regret-scale-pins-the-regret-coefficient.md)
- [Nontrivial regret forces the commitment utility to have norm below one](nontrivial-regret-forces-commitment-utility-norm-below-one.md)
- [Integrals of support functions determine a measure](support-function-integrals-determine-the-measure.md)

The source's proof (Appendix C.3):

- Part 1, "if": direct computation of $v'$ and $r'$, then Theorem 3.
- Part 1, "only if": Theorem 3 gives the scale $\|v'\|/\|v\|$. Lemma 16 gives $K'$ with $\alpha = (1-\|v'\|)/(1-\|v\|)$. Comparing regrets gives equal support-function integrals for $\mu'$ and $\alpha\mu + (1-\alpha)\delta_{v/\|v\|}$, and Lemma 18 gives equality of the measures.
- Part 2 is the same with $v = v' = 0$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>. (not read; unverified)
    - Locations: Section 3.2 (Lemma 3 and the definition of a nontrivial regret preference, Axiom 6, Lemma 4, Theorem 4, footnote 11); Appendix C.3.
    - The bounds $0 < \|v\| < 1$ in part 1 are the source's Lemma 4 and its Lemma 17, used in Appendix C.3.
    - Footnote 11 notes the restriction that $\alpha \mu + (1-\alpha)\delta_{v/\|v\|}$ be nonnegative. The page meets it by taking $\mu'$ to be a probability measure.
