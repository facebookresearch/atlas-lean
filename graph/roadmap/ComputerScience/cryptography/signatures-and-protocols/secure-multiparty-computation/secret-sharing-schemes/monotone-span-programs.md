# Monotone span programs and linear secret sharing

Let $\mathbb{F}$ be a field and $d \ge 0$. A *monotone span program* with $d+1$ columns assigns to each party $P$ a number $r_P \ge 0$ of rows and a matrix $M_P \in \mathbb{F}^{r_P \times (d+1)}$ whose rows are ordered. It *accepts* a finite coalition $S$ if the vector $e_1 = (1, 0, \dots, 0) \in \mathbb{F}^{d+1}$ lies in the linear span of all the rows of the matrices $M_P$, $P \in S$; the empty coalition, which has no rows, is never accepted.

Now let $\mathbb{F}$ be finite. The **linear secret-sharing scheme** of the program shares a secret $z \in \mathbb{F}$ as follows:

- draw $\rho \in \mathbb{F}^{d}$ uniformly at random, and give each party $P$ the list of the entries of $M_P\,(z, \rho)^{\mathsf T}$ in row order (the empty list when $r_P = 0$);
- the authorized coalitions are exactly the accepted ones;
- an authorized coalition $S$ reconstructs by applying a fixed recombination vector $\lambda$ with $\sum_{P \in S} \sum_{i} \lambda_{P,i}\, (M_P)_i = e_1$ to its share entries, a missing entry being read as $0$; an unauthorized coalition outputs $0$.

This is a secret-sharing scheme: for every seed $\rho$ and secret $z$, an authorized coalition reconstructs $z$, and for an unauthorized coalition the joint distribution of its shares is the same for every secret.

## Remarks

The source's claims beyond the statement above. [Acceptance is monotone](../accepts-mono.md): "The set $L(P)$ is clearly monotone: if $e_1$ is in the row span of $\{M_i\}_{i\in J}$ then it is also in the row span of $\{M_i\}_{i\in J'}$ for every superset $J'$ of $J$" (Boneh and Shoup, Section 22.5.2.1). [Any recombination vector reconstructs](../reconstruct-of-coefficients.md): "The parties in $B$ can reconstruct the secret by computing $v(N\mathbf r)$ since $v(N\mathbf r) = (vN)\mathbf r = e_1 \cdot \mathbf r = k$" (Beimel, Section 3.5, proof of Claim 2). [Two programs are equivalent](../share-law-equivalent-iff.md) "if for all $\alpha \in \mathbb{Z}_q$ the distributions $G(\alpha)$ and $G'(\alpha)$ are identical" (Boneh and Shoup, Definition 22.23).

## Sources

- Amos Beimel, "Secret-Sharing Schemes: A Survey", Coding and Cryptology, Lecture Notes in Computer Science, Springer, 2011, pp. 11–46, Section 3.5, Definition 4 and Claim 2.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 22.5.2: Definitions 22.21–22.23 and Construction 22.2 (monotone span programs, the derived linear scheme and equivalence of programs).
