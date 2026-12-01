# Bayes chain-ladder model

Let $C_{i,j}$, $i = 0, \dots, I$, $j = 0, \dots, J$, be cumulative claims of accident year $i$ after $j$ development years, observed at time $I$ on the trapezoid $\mathcal D_I = \{C_{i,j} : i + j \le I\}$, with $C_{i,j} > 0$, individual development factors $Y_{i,j} = C_{i,j+1}/C_{i,j}$, column sums $S_j^{[k]} = \sum_{i=0}^k C_{i,j}$ for $k \le I - j$, and $\mathcal B_j = \{C_{i,k} : i + k \le I,\ k \le j\}$. In the Bayes chain-ladder model the chain-ladder factors are random, $\mathbf F = (F_0, \dots, F_{J-1})$, and:

- (B1) given $\mathbf F$, the cumulative claims of different accident years are independent;
- (B2) given $\mathbf F$ and $C_{i,0}, \dots, C_{i,j}$, the conditional law of $Y_{i,j}$ depends only on $F_j$ and $C_{i,j}$, with $\mathbb E[Y_{i,j} \mid \mathbf F, C_{i,0}, \dots, C_{i,j}] = F_j$ and $\operatorname{Var}[Y_{i,j} \mid \mathbf F, C_{i,0}, \dots, C_{i,j}] = \sigma_j^2(F_j)/C_{i,j}$;
- (B3) $F_0, \dots, F_{J-1}$ are independent and positive.

Given $\mathbf F$ these are Mack's chain-ladder assumptions, with the stronger requirement that the whole conditional law, not only its first two moments, depend on the last observation. The Bayes chain-ladder predictor of the ultimate claim is $C^{\mathrm{Bayes}}_{i,J} = C_{i,I-i}\prod_{j=I-i}^{J-1} F_j^{\mathrm{Bayes}}$ with $F_j^{\mathrm{Bayes}} = \mathbb E[F_j \mid \mathcal D_I]$.

## Depends on

- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md): assumptions (B1) and (B3).
- [Conditional expectation given a σ-field](../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): conditional moments in (B2) and the Bayes predictor.
- [Chain-ladder forecast under Mack's conditional-mean assumptions](../mack-chain-ladder-conditional-forecast.md): given F the model satisfies Mack's chain-ladder assumptions.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- A. Gisler and M. V. Wüthrich, "Credibility for the chain ladder reserving method", *ASTIN Bulletin* 38(2):565–600, 2008, <https://doi.org/10.2143/AST.38.2.2033354>, Section 2 (notation (2.3)–(2.7), (2.12)–(2.15)), Model Assumptions 3.1 and (4.1). The credibility estimator of Theorem 4.3 is not stated: as printed, the credibility weight (4.6) has numerator $S_{j+1}^{[I-j-1]}$, which is inconsistent with the mean square error identity (4.10).
