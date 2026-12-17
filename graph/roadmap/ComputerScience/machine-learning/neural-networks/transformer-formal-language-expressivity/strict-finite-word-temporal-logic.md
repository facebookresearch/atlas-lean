# Strict linear temporal logic on finite words

Fix a finite alphabet $\Sigma$. The formulas of strict linear temporal logic are built from the letter tests $Q_\sigma$ for $\sigma\in\Sigma$ and the truth constants $0,1$, using negation, conjunction, disjunction, and the binary operators $\mathsf{Since}$ and $\mathsf{Until}$. Evaluate a formula at a position $i\in[n]=\{1,\ldots,n\}$ of a nonempty word $w=w_1\cdots w_n$. The test $Q_\sigma$ holds exactly when $w_i=\sigma$, and the constants and Boolean connectives have their usual truth values. The formula $\alpha\mathbin{\mathsf{Since}}\beta$ holds at $i$ exactly when some $j\in[n]$ with $j<i$ satisfies $\beta$ and every $k\in[n]$ with $j<k<i$ satisfies $\alpha$. The formula $\alpha\mathbin{\mathsf{Until}}\beta$ holds at $i$ exactly when some $j\in[n]$ with $i<j$ satisfies $\beta$ and every $k\in[n]$ with $i<k<j$ satisfies $\alpha$. Thus neither endpoint must satisfy $\alpha$, and the test of $\alpha$ is vacuous for adjacent endpoints. The language defined by a formula consists of the nonempty words on which it holds at the last position $n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Yang, D. Chiang, and D. Angluin, "Masked hard-attention transformers recognize exactly the star-free languages", Advances in Neural Information Processing Systems 37 (NeurIPS 2024), doi:10.52202/079017-0327, Section 3.4, pp. 5–6.
