# Full strand-symmetric model is identifiable

This page asks whether a rooted, non-stationary, strand-symmetric Markov model of nucleotide substitution can be recovered in full from the joint distribution of states at its leaves. This covers the tree and its root, and also the root distribution and every edge transition matrix, including the labelling of states at internal nodes.

**Setting.** A Markov model on a tree has root distribution $\pi$ and edge transition matrices $P^{uv}$ (child $v$ further from the root than $u$); the root may have degree $1$, $2$ or $3$ and all other internal nodes have degree $3$. Each node $s$ carries a state $X_s$ in $\{\mathrm A,\mathrm C,\mathrm G,\mathrm T\}$, with the states ordered as $(\mathrm A,\mathrm C,\mathrm G,\mathrm T)$. The distribution of the state at node $m$ is $\pi^m$, with $\pi^m(i)=\Pr(X_m=i)$, and $P^{uv}(i,j)=\Pr(X_v=j\mid X_u=i)$. The joint leaf distribution is the joint distribution of the states at all leaves. A permutation matrix is a matrix with exactly one entry $1$ in each row and each column and all other entries $0$, and $I$ is the identity matrix.

A $4\times4$ matrix $M$ is *strand-symmetric* if it has the form
$$M=\begin{pmatrix}\delta&\alpha&\beta&\gamma\\ \zeta&\phi&\eta&\theta\\ \theta&\eta&\phi&\zeta\\ \gamma&\beta&\alpha&\delta\end{pmatrix}.$$
A probability vector $\pi$ with four entries is *compositionally asymmetric* if all its entries are non-zero and $\pi(1)\ne\pi(4)$, $\pi(2)\ne\pi(3)$, $\pi(1)/\pi(4)\ne\pi(2)/\pi(3)$ and $\pi(1)/\pi(4)\ne\pi(3)/\pi(2)$.

A set $\mathcal M$ of matrices is *reconstructible from rows* if $RM\notin\mathcal M$ for every $M\in\mathcal M$ and permutation matrix $R\ne I$ (e.g. matrices whose diagonal is the largest entry of each column). The set $\mathcal S(\mathcal M)$ *sympathetic* to $\mathcal M$ contains all $M$ with $RM\notin\mathcal M$ for every $R\ne I$; it includes long-branch matrices that are not themselves in $\mathcal M$.

**Theorem.** Assume (A) every internal node distribution $\pi^m$ is compositionally asymmetric and, for each edge, (B) $P^{uv}$ is invertible, (C) not a permutation matrix, and (D) strand-symmetric. Let $\mathcal M$ be reconstructible from rows. If in addition (E) from every internal node there is a path to a leaf whose edge matrices lie in $\mathcal M$, and (F) every edge matrix lies in $\mathcal S(\mathcal M)$, then the topology, root position, root distribution and all transition matrices are identifiable from the joint leaf distribution, already for two or more leaves.

## Expansion

Standard reversible models such as GTR, and even the general Markov model, cannot be fitted to fewer than three sequences: hidden-state labels are only determined up to permutation. Here every cherry is identifiable up to $8$ relabellings by the two-taxon lemma. The remaining label ambiguity at internal nodes is resolved by requiring a path of "short" edges (in $\mathcal M$) from each internal node to a leaf, while sympathy allows other edges to be long.

## Depends on

- [Two-taxon identifiability of non-stationary strand-symmetric Markov models](two-taxon-identifiability-of-non-stationary-strand-symmetric-markov-models.md)
- [Rooted topology from pairwise leaf distributions](rooted-topology-from-pairwise-leaf-distributions.md)

## Proof depends on

None.

## Sources

- Benjamin D. Kaehler, "Full Reconstruction of Non-Stationary Strand-Symmetric Models on Rooted Phylogenies", arXiv:1610.05057 (2016), Section 3, Theorem 3.1, <https://doi.org/10.48550/arXiv.1610.05057>.
