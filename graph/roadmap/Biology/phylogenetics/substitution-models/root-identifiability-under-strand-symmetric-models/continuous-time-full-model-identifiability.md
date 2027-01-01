# Continuous-time full model identifiability

Phylogenetic software usually fits continuous-time models, in which each edge transition matrix is the exponential of a rate matrix. This page asks whether a rooted, non-stationary model whose rate matrices are strand-symmetric can be recovered in full from the joint distribution of states at its leaves.

**Setting.** A Markov model on a tree has root distribution $\pi$ and edge transition matrices $P^{uv}$ (child $v$ further from the root than $u$); the root may have degree $1$, $2$ or $3$ and all other internal nodes have degree $3$. Each node $s$ carries a state $X_s$ in $\{\mathrm A,\mathrm C,\mathrm G,\mathrm T\}$, with the states ordered as $(\mathrm A,\mathrm C,\mathrm G,\mathrm T)$. The distribution of the state at node $m$ is $\pi^m$, with $\pi^m(i)=\Pr(X_m=i)$, and $P^{uv}(i,j)=\Pr(X_v=j\mid X_u=i)$. The joint leaf distribution is the joint distribution of the states at all leaves. A quantity is *identifiable* from the joint leaf distribution if any two models that satisfy the assumptions and induce the same joint leaf distribution have the same value of it, up to a relabelling of internal nodes. A permutation matrix is a matrix with exactly one entry $1$ in each row and each column and all other entries $0$, and $I$ is the identity matrix.

$P^{uv}$ has a *unique logarithm* $Q^{uv}=\log P^{uv}$ with non-negative off-diagonal entries if there is exactly one matrix $Q^{uv}$ with $\exp Q^{uv}=P^{uv}$ whose off-diagonal entries are all non-negative, where $\exp$ is the matrix exponential. This $Q^{uv}$ is the rate matrix of the edge.

A $4\times4$ matrix $M$ is *strand-symmetric* if it has the form

$$M=\begin{pmatrix}\delta&\alpha&\beta&\gamma\\ \zeta&\phi&\eta&\theta\\ \theta&\eta&\phi&\zeta\\ \gamma&\beta&\alpha&\delta\end{pmatrix}.$$

A probability vector $\pi$ with four entries is *compositionally asymmetric* if all its entries are non-zero and $\pi(1)\ne\pi(4)$, $\pi(2)\ne\pi(3)$, $\pi(1)/\pi(4)\ne\pi(2)/\pi(3)$ and $\pi(1)/\pi(4)\ne\pi(3)/\pi(2)$.

A set $\mathcal M$ of matrices is *reconstructible from rows* if $RM\notin\mathcal M$ for every $M\in\mathcal M$ and permutation matrix $R\ne I$. The set $\mathcal S(\mathcal M)$ *sympathetic* to $\mathcal M$ contains all $M$ with $RM\notin\mathcal M$ for every $R\ne I$.

The conditions are: (A) every internal node distribution $\pi^m$ is compositionally asymmetric and, for each edge, (B) $P^{uv}$ is invertible and (C) not a permutation matrix; for a set $\mathcal M$ reconstructible from rows, (E) from every internal node there is a path to a leaf whose edge matrices lie in $\mathcal M$, and (F) every edge matrix lies in $\mathcal S(\mathcal M)$. In discrete time, (A)–(F) with (D) each $P^{uv}$ strand-symmetric give that the topology, root position, root distribution and all transition matrices are identifiable from the joint leaf distribution ([Full strand-symmetric model is identifiable](full-strand-symmetric-model-is-identifiable.md)).

**Theorem.** Assume (A), (B), (C), (E) and (F) for a set $\mathcal M$ reconstructible from rows. Assume also that each $P^{uv}$ has a unique logarithm $Q^{uv}=\log P^{uv}$ with non-negative off-diagonal entries, and, in place of (D), that $Q^{uv}$ is strand-symmetric. Then the topology, root position, root distribution and all transition matrices, and so the rate matrices $Q^{uv}$, are identifiable from the joint leaf distribution.

## Depends on

- [Full strand-symmetric model is identifiable](full-strand-symmetric-model-is-identifiable.md)

## Proof depends on

None.

## Sources

- Benjamin D. Kaehler, "Full Reconstruction of Non-Stationary Strand-Symmetric Models on Rooted Phylogenies", arXiv:1610.05057 (2016), Section 2 (notation), Definitions 3.1–3.2; Section 3, Definitions 3.3–3.4 and Theorem 3.2, <https://doi.org/10.48550/arXiv.1610.05057>.
