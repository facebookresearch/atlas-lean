# Quotients by compatible ideals in a filtered diagram

Let $(R_j)_{j\in J}$ be a diagram of commutative rings with identity indexed by a nonempty small filtered category, with unital maps. Let $L$ be its colimit ring of stage representatives. Write $\iota_j:R_j\to L$ for the structure maps. For each $j$, choose an ideal $A_j\subseteq R_j$ such that every transition sends its source ideal into its target ideal. The union $A=\bigcup_j\iota_j(A_j)$ is an ideal of $L$.

There is a quotient diagram $Q=(Q_j)_{j\in J}$, with natural unital maps $q_j:R_j\to Q_j$ and isomorphisms $\alpha_j:Q_j\cong R_j/A_j$ such that $\alpha_j\circ q_j$ is the quotient projection. Writing $\kappa_j:Q_j\to\varinjlim_{j\in J}Q_j$ for the colimit maps, there is an isomorphism

$$
\Phi:\varinjlim_{j\in J}Q_j\;\xrightarrow{\ \sim\ }\;L/A
$$

with $\Phi(\kappa_j(q_j(a)))=\iota_j(a)+A$ for every $j\in J$ and $a\in R_j$.

## Remarks

The source's claims beyond the statement above. The source uses this identification to show that $A$ is prime when every $A_j$ is prime, and maximal when every $A_j$ is maximal (Altman and Kleiman, 2013, Exercise (7.15) and its solution, pp. 46 and 184). The source proves the description of $A$ as a union for submodules of any filtered direct limit of modules (Altman and Kleiman, 2013, Exercise (7.16) and its solution, pp. 46 and 184).

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, solution to Exercise (7.15), p. 184, for the quotient identification, and Exercise (7.16) and solution, pp. 46 and 184, for the image of the filtered system of additive subgroups.
