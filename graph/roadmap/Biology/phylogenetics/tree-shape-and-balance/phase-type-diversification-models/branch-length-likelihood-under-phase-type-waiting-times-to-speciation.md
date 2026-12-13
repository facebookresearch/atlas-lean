# Branch-length likelihood under phase-type waiting times to speciation

**Phase-type law.** Let $\boldsymbol\alpha$ be a probability vector on the transient states $\{1,\dots,n\}$, $n \ge 1$, of a continuous-time Markov chain with absorbing state $n+1$ and generator $\begin{pmatrix}\mathbf Q&\mathbf q\\ \mathbf 0&0\end{pmatrix}$, where $\mathbf Q$ has nonnegative off-diagonal entries, negative diagonal entries and nonpositive row sums, $\mathbf q=-\mathbf Q\mathbf 1$, $\mathbf Q$ is invertible and $\boldsymbol\alpha e^{\mathbf Qz}\mathbf 1 \to 0$ as $z \to \infty$. Write $\mathrm{PH}(\boldsymbol\alpha,\mathbf Q)$ for the law of the absorption time $Z$.

A **Coxian** representation has $\boldsymbol\alpha=(1,0,\dots,0)$ and bidiagonal $\mathbf Q$ with $Q_{ii}=-\lambda_i$, $\lambda_i > 0$, and $Q_{i,i+1}=p_i\lambda_i$ with $0<p_i\le 1$: the chain moves through phases in order and may exit early from any phase.

**Theorem.**

1. $\mathrm{PH}(\boldsymbol\alpha,\mathbf Q)$ is a probability measure on $\mathbb R$, with

    $$F_Z(z)=1-\boldsymbol\alpha e^{\mathbf Qz}\mathbf 1,\qquad \mathbb P(Z > z) = \boldsymbol\alpha e^{\mathbf Qz}\mathbf 1 \qquad (z \ge 0),$$

    density $f_Z(z)=\boldsymbol\alpha e^{\mathbf Qz}\mathbf q$ at $z > 0$ and mean $\mathbb E(Z)=-\boldsymbol\alpha\mathbf Q^{-1}\mathbf 1$.
2. For a rooted full binary tree $T$ with positive branch lengths, internal branches (root branch included) of lengths $b_1,\dots,b_k$ and pendant branches of lengths $\tilde b_1,\dots,\tilde b_\ell$, one has $k=\ell-1$, and the likelihood in which each internal branch contributes the density of its length and each pendant branch the survival probability of its length under $\mathrm{PH}(\boldsymbol\alpha,\mathbf Q)$ is

    $$\mathcal L(T\mid\boldsymbol\alpha,\mathbf Q)=\prod_{i=1}^{k}\boldsymbol\alpha e^{\mathbf Qb_i}\mathbf q\;\times\;\prod_{j=1}^{\ell}\boldsymbol\alpha e^{\mathbf Q\tilde b_j}\mathbf 1 ;$$

    with tip permutations counted it is multiplied by $(\ell-1)!$, and the likelihood of a set of trees is the product of their likelihoods.
3. Independent waiting times $W_1, \dots, W_\ell \sim \mathrm{PH}(\boldsymbol\alpha,\mathbf Q)$ satisfy $\mathbb P(W_j > \tilde b_j \text{ for all } j) = \prod_j \boldsymbol\alpha e^{\mathbf Q\tilde b_j}\mathbf 1$ for $\tilde b_j \ge 0$.
4. Every Coxian representation satisfies the conditions above. With one exponential phase ($\mathbf Q=-\lambda$), $f_Z(b) = \lambda e^{-\lambda b}$ and $\mathbb P(Z > b) = e^{-\lambda b}$ for $b \ge 0$, and the likelihood is the Yule branch-length likelihood $\prod_i\lambda e^{-\lambda b_i}\prod_j e^{-\lambda\tilde b_j}$.

## Sources

- A. C. Soewongsono, B. R. Holland, M. M. O'Reilly, "The shape of phylogenies under phase-type distributed times to speciation and extinction", Bulletin of Mathematical Biology 84(10) (2022) 118, <https://doi.org/10.1007/s11538-022-01072-w>, PMCID PMC9474389. Definitions 1–2, Theorem 1, Section 2.4, Eqs. (14)–(17).
