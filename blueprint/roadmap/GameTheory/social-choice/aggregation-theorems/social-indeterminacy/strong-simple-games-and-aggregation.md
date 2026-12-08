# Strong simple games, information aggregation and social indeterminacy

Let $N$ be a finite set of voters. A *simple game* $G$ on $N$ is a function $v$ from the subsets of $N$ to $\{0, 1\}$ with $v(\emptyset) = 0$ and $v(N) = 1$; a coalition $S$ is *winning* if $v(S) = 1$. $G$ is *strong* if $v(S) + v(N \setminus S) = 1$ for every $S \subseteq N$. For $p \in [0, 1]$, $P_p(G)$ is the probability that $v(S) = 1$ when each voter belongs to $S$ independently with probability $p$.

For a finite set $A$ of alternatives, a strong simple game $G$ defines a social welfare function $F_G$: for a profile $(R_1, \dots, R_n)$ of strict linear orders on $A$, $a$ is socially preferred to $b$ exactly when the set of voters who prefer $a$ to $b$ is winning. Because $G$ is strong, the social preference is a *tournament* on $A$: for any two distinct alternatives exactly one is preferred to the other. The *image* of $F_G$ is the set of tournaments $F_G(R_1, \dots, R_n)$ over all profiles.

A sequence $(G_k)_{k \ge 1}$ of strong simple games, $G_k$ on a finite set $N_k$, has *asymptotically complete aggregation of information* if $P_p(G_k) \to 1$ as $k \to \infty$ for every $p > 1/2$. It *leads to complete social indeterminacy* if for every finite set $A$ of alternatives and every tournament $R$ on $A$ there is $k_0$ such that $R$ is in the image of $F_{G_k}$ for every $k \ge k_0$.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- G. Kalai, "Social Indeterminacy", *Econometrica* 72(5) (2004), 1565–1581, <https://doi.org/10.1111/j.1468-0262.2004.00543.x>; published version, on G. Kalai's page: <https://gilkalai.wordpress.com/wp-content/uploads/2009/05/indeterminacy.pdf>. Section 1 (simple games), Definitions 1.2 and 1.4, and the description of neutral social welfare functions by strong simple games. The source calls tournaments "asymmetric relations".
