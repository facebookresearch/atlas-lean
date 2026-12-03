# Support functions of menus

Let $Z$ be a finite set with $|Z| \ge 2$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\}$$

(a compact subset of $\mathbb R^Z$), and $u(p) = u \cdot p$ for $p \in \Delta(Z)$. For a nonempty closed $A \subseteq \Delta(Z)$, its *support function* is $\sigma_A(u) = \max_{p \in A} u \cdot p$, a continuous function on $\mathcal U$. Mixtures of sets are

$$\lambda A + (1-\lambda) B = \{\lambda a + (1-\lambda) b : a \in A, b \in B\}.$$

$p^*$ is the uniform lottery.

**Lemma.** For nonempty closed $A, B \subseteq \Delta(Z)$, $\lambda \in [0,1]$ and $u \in \mathcal U$:

1. $\sigma_{\lambda A + (1-\lambda) B}$ $= \lambda \sigma_A + (1-\lambda) \sigma_B$;
2. $\sigma_{A \cup B} = \max(\sigma_A, \sigma_B)$, and $\sigma_{\operatorname{conv}(A \cup B)} = \max(\sigma_A, \sigma_B)$;
3. $\sigma_{\{p\}}(u) = u \cdot p$; in particular $\sigma_{\{p^*\}} = 0$;
4. if $0 \le \varepsilon \le 1/|Z|$ and $C = \{p \in \Delta(Z) : \|p - p^*\| \le \varepsilon\}$, then $\sigma_C$ is the constant $\varepsilon$;
5. $|\sigma_A(u) - \sigma_B(u)| \le d_h(A, B)$, where

    $$d_h(A, B) = \max\{\max_{a \in A} \min_{b \in B} \|a - b\|,\ \max_{b \in B} \min_{a \in A} \|a - b\|\}$$

    is the Hausdorff distance for the Euclidean norm.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites.

1. The maximum of the linear function $u \cdot (\lambda a + (1-\lambda) b)$ over $a \in A$, $b \in B$ separates into the two maxima.
2. A maximum over a union is the larger of the two maxima. A linear function attains its maximum over the convex hull of a compact set at a point of the set, since a convex combination is at most the largest term.
3. This holds by definition, and $u \cdot p^* = \tfrac{1}{|Z|} \sum_z u_z = 0$.
4. Cauchy–Schwarz and $u \cdot p^* = 0$ give $u \cdot p = u \cdot (p - p^*) \le \|p - p^*\| \le \varepsilon$. The point $p = p^* + \varepsilon u$ lies in $C$, because $|\varepsilon u_z| \le 1/|Z|$ keeps every coordinate nonnegative and the coordinates sum to $1$, and it attains $u \cdot p = \varepsilon$.
5. Take $a \in A$ with $u \cdot a = \sigma_A(u)$ and $b \in B$ with $\|a - b\| \le d_h(A, B)$ (both exist because $A$ and $B$ are compact). Cauchy–Schwarz and $\|u\| = 1$ give

    $$\sigma_A(u) = u \cdot a \le u \cdot b + \|a - b\| \le \sigma_B(u) + d_h(A, B);$$

    exchange $A$ and $B$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix A, Lemma 6 (p. 289). Part 3 there is proved as above. Parts 1–2 of the source's Lemma 6 (inclusion and mixtures) are cited to Rockafellar (1970) and Schneider (1993, Theorem 1.7.5).
    - The mixture and union identities on this page are elementary, and their derivations are written here.
    - The identity for $A \cup B$ is used by Sarver in Appendix C.4 ($\sigma_{A \cup B} - \sigma_A = \max(\sigma_B - \sigma_A, 0)$).
    - Part 5 is the page's addition. It is the estimate behind the continuity of the additive EU representation that Sarver's Lemma 10 cites to the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007); it is written here for the [Hausdorff continuity page](strong-continuity-implies-hausdorff-continuity.md).
