# Support functions of menus

Let $Z$ be a finite set with $|Z| \ge 2$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\}$$

(a compact subset of $\mathbb R^Z$), and $u(p) = u \cdot p$ for $p \in \Delta(Z)$. For a nonempty closed $A \subseteq \Delta(Z)$, its *support function* is $\sigma_A(u) = \max_{p \in A} u \cdot p$, a continuous function on $\mathcal U$. Mixtures of sets are

$$\lambda A + (1-\lambda) B = \{\lambda a + (1-\lambda) b : a \in A, b \in B\}.$$

$p^*$ is the uniform lottery.

**Lemma.** For nonempty closed $A, B \subseteq \Delta(Z)$, $\lambda \in [0,1]$ and $u \in \mathcal U$:

1. if $A$ and $B$ are convex, $\sigma_{\lambda A + (1-\lambda) B} = \lambda \sigma_A + (1-\lambda) \sigma_B$;
2. $\sigma_{A \cup B} = \max(\sigma_A, \sigma_B)$;
3. $\sigma_{\{p\}}(u) = u \cdot p$; in particular $\sigma_{\{p^*\}} = 0$;
4. if $0 \le \varepsilon \le 1/|Z|$ and $C = \{p \in \Delta(Z) : \|p - p^*\| \le \varepsilon\}$, then $\sigma_C$ is the constant $\varepsilon$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites.

3. This holds by definition, and $u \cdot p^* = \tfrac{1}{|Z|} \sum_z u_z = 0$.
4. Cauchy–Schwarz and $u \cdot p^* = 0$ give $u \cdot p = u \cdot (p - p^*) \le \|p - p^*\| \le \varepsilon$. The point $p = p^* + \varepsilon u$ lies in $C$, because $|\varepsilon u_z| \le 1/|Z|$ keeps every coordinate nonnegative and the coordinates sum to $1$, and it attains $u \cdot p = \varepsilon$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix A, Lemma 6 (p. 289). Parts 3–4 follow Lemma 6, part 3, and are proved as above. Part 1 is Lemma 6, part 2 (cited by Sarver to Rockafellar (1970) and Schneider (1993, Theorem 1.7.5)). Part 2 is used by Sarver in Appendix C.4 ($\sigma_{A \cup B} - \sigma_A = \max(\sigma_B - \sigma_A, 0)$).
