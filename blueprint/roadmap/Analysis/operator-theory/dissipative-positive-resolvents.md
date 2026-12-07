# One surjective positive shift gives all positive resolvents

Let $H$ be a real or complex Hilbert space and $A:D\to H$ a linear operator on a linear subspace $D\subseteq H$. Suppose $\operatorname{Re}\langle Ax,x\rangle\le 0$ for all $x\in D$ and that $\mu I_D-A:D\to H$ is surjective for some real $\mu>0$. Then $\lambda I_D-A$ is bijective for every real $\lambda>0$, and the inverse $R(\lambda):H\to H$, valued in $D$, satisfies $\lVert R(\lambda)\rVert\le 1/\lambda$. On $D$ the operator $A$ is closed, in the sense that its graph in $H\times H$ is closed.

## Proof sketch

For every positive shift the dissipative bound gives injectivity and the bound $1/\lambda$ for the inverse on its range. At a surjective shift $s>0$ one has the factorization

$$
\lambda I_D-A=(I_H+(\lambda-s)R(s))(sI_D-A).
$$

If $|\lambda-s|<s$, the second term in the first factor has norm less than one, so the first factor is invertible by the convergent Neumann series in the Banach algebra of bounded operators. The set of surjective shifts in $(0,\infty)$ is therefore open. It is also relatively closed: at a positive limit $\lambda$ of surjective shifts, take one such $s$ close enough that $|\lambda-s|<s$. The set is nonempty by hypothesis, so connectedness makes it all of $(0,\infty)$. The inverse bound already proved on the range now holds on all of $H$.

To see closedness, suppose $x_n\in D$, $x_n\to x$ and $Ax_n\to y$. At any positive shift $s$, continuity of $R(s)$ yields $x=R(s)(s x-y)\in D$, and hence $(sI_D-A)x=s x-y$, so $Ax=y$.

## Proof depends on

- [Hilbert dissipativity and the shifted norm bound](hilbert-dissipativity-shifted-norm.md)

## Sources

- Gunter Lumer and R. S. Phillips, *Dissipative operators in a Banach space*, Pacific J. Math. **11** (1961), 679–698, [published paper](https://doi.org/10.2140/pjm.1961.11.679), Lemma 3.1, p. 686, and the positive-resolvent continuation in the proof of Theorem 3.1, pp. 686–687. The proof here spells out the continuation with the norm bound and does not invoke the subsequent semigroup generation theorem.
