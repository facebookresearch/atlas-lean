# A mixture of two priors satisfies beliefs-determine-preferences exactly when both do

Let $p'$ and $p''$ be priors on a [private-values type space](private-values-type-spaces-and-common-priors.md) $\Theta$ and $\alpha \in (0, 1)$. Then the prior $\alpha p' + (1 - \alpha) p''$ is a [BDP prior](beliefs-determine-preferences-priors.md) for bidder $i$ if and only if both $p'$ and $p''$ are BDP priors for bidder $i$. In particular, a nondegenerate convex combination of a BDP prior and an NBDP prior for bidder $i$, or of two NBDP priors for bidder $i$, is an NBDP prior for bidder $i$.

## Proof sketch

*Only if.* Let $S \subseteq \Theta_i$ be a measurable set witnessing that $p = \alpha p' + (1 - \alpha) p''$ is a BDP prior for bidder $i$: $p|_{\Theta_i}(S) = 1$ and no two distinct types in $S$ hold the same beliefs. Then $\alpha\, p'|_{\Theta_i}(\Theta_i \setminus S)$ $\le p|_{\Theta_i}(\Theta_i \setminus S) = 0$, so $p'|_{\Theta_i}(S) = 1$ and $S$ witnesses that $p'$ is a BDP prior for bidder $i$; likewise for $p''$.

*If.* Let $\Theta^{p'}_i$ and $\Theta^{p''}_i$ witness that $p'$ and $p''$ are BDP priors for bidder $i$. Since the belief map is injective on each of them and distinct types differ in belief or valuation, each is the graph of a function $\Phi'_i$, $\Phi''_i$ from a set of beliefs $B'_i$, $B''_i$ to valuations; $\hat b_i$ is a Borel map that is injective on these Borel subsets of the Polish space $\Theta_i$, so $B'_i$ and $B''_i$ are Borel by the Lusin–Souslin theorem, and so is $B_0 = \{b \in B'_i \cap B''_i : \Phi'_i(b) \neq \Phi''_i(b)\}$. It suffices that $B_0 \times V_i$ has $p$-probability $0$, since then the graph of the function equal to $\Phi'_i$ on $B'_i$ and to $\Phi''_i$ elsewhere carries $p$-probability $1$. Fix a bidder $j \neq i$ and let $\bar\Theta^{p'}_j$ be the set of types of $j$ that assign probability $1$ to $\Theta^{p'}_i$; since $p'$ is a common prior, $p'|_{\Theta_j}(\bar\Theta^{p'}_j) = 1$, and $p'$-almost every type of $i$ assigns probability $1$ to $\bar\Theta^{p'}_j$; likewise for $p''$. Every type of $j$ in $\bar\Theta^{p'}_j \cap \bar\Theta^{p''}_j$ assigns probability $1$ to $\Theta^{p'}_i \cap \Theta^{p''}_i$, hence probability $0$ to $B_0 \times V_i$, and integrating over the types of $j$ under the common prior $p$ shows that $\Theta^{p'}_i \cap \Theta^{p''}_i$ and $(B'_i \cap B''_i) \times V_i$ have the same $p$-probability, so the two graphs coincide $p$-almost surely on $B'_i \cap B''_i$.

## Depends on

- [Private-values type spaces and common priors](private-values-type-spaces-and-common-priors.md)
- [Beliefs-determine-preferences priors](beliefs-determine-preferences-priors.md)

## Proof depends on

None.

## Sources

- Aviad Heifetz and Zvika Neeman, "On the Generic (Im)Possibility of Full Surplus Extraction in Mechanism Design", Econometrica 74(1) (2006), 213–233, doi:10.1111/j.1468-0262.2006.00654.x, Section 2.3, Definition 1 (p. 216), Proposition 1 and example (2) (pp. 216–217); the if direction as proved in the Appendix, Proof of Proposition 1 (pp. 229–231).
