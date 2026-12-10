# Continuous-time maximum likelihood is consistent

This page concerns estimation from data: an alignment of independent sites drawn from a rooted, non-stationary continuous-time Markov model with strand-symmetric rate matrices on a fixed set of leaves. It asks whether maximum likelihood recovers the topology, root distribution and edge rate matrices as the alignment grows.

**Setting.** A Markov model on a tree has root distribution $\pi$ and edge transition matrices $P^{uv}$ (child $v$ further from the root than $u$); the root may have degree $1$, $2$ or $3$ and all other internal nodes have degree $3$. Each node $s$ carries a state $X_s$ in $\{\mathrm A,\mathrm C,\mathrm G,\mathrm T\}$, with the states ordered as $(\mathrm A,\mathrm C,\mathrm G,\mathrm T)$. The distribution of the state at node $m$ is $\pi^m$, with $\pi^m(i)=\Pr(X_m=i)$, and $P^{uv}(i,j)=\Pr(X_v=j\mid X_u=i)$. A permutation matrix is a matrix with exactly one entry $1$ in each row and each column and all other entries $0$, and $I$ is the identity matrix.

$P^{uv}$ has a *unique logarithm* $Q^{uv}=\log P^{uv}$ with non-negative off-diagonal entries if there is exactly one matrix $Q^{uv}$ with $\exp Q^{uv}=P^{uv}$ whose off-diagonal entries are all non-negative, where $\exp$ is the matrix exponential. This $Q^{uv}$ is the rate matrix of the edge.

A site is one observation of the states at all leaves, and sites are independent. The maximum likelihood estimator from $n$ sites is the topology, root distribution and set of edge rate matrices that maximise the likelihood of those sites over the model class. It is *strongly consistent* if, for every model in the class that generates the sites, the estimate converges almost surely to that model's topology, root distribution and rate matrices as $n\to\infty$.

A $4\times4$ matrix $M$ is *strand-symmetric* if it has the form
$$M=\begin{pmatrix}\delta&\alpha&\beta&\gamma\\ \zeta&\phi&\eta&\theta\\ \theta&\eta&\phi&\zeta\\ \gamma&\beta&\alpha&\delta\end{pmatrix}.$$
A probability vector $\pi$ with four entries is *compositionally asymmetric* if all its entries are non-zero and $\pi(1)\ne\pi(4)$, $\pi(2)\ne\pi(3)$, $\pi(1)/\pi(4)\ne\pi(2)/\pi(3)$ and $\pi(1)/\pi(4)\ne\pi(3)/\pi(2)$.

The conditions are: (A) every internal node distribution $\pi^m$ is compositionally asymmetric and, for each edge, (B) $P^{uv}$ is invertible and (C) not a permutation matrix; (E) from every internal node there is a path to a leaf whose edge matrices lie in a set $\mathcal M$ of matrices.

$\overline{\mathcal M}$ is the closure of $\mathcal M$ under the Euclidean metric, and $B_\epsilon(X)$ is the open Euclidean ball of radius $\epsilon$ centred at $X$. $\mathcal M$ is *strongly* reconstructible from rows if $RM\notin\overline{\mathcal M}$ for every $M\in\mathcal M$ and permutation matrix $R\ne I$. The long-branch class $\mathcal S_\epsilon(\mathcal M)$ is *strongly* sympathetic to $\mathcal M$: it contains all $M$ such that, for every $R\ne I$, $B_\epsilon(RM)\cap\mathcal M=\varnothing$ for some $\epsilon>0$.

**Theorem.** Assume (A), (B), (C) and (E) on a fixed set of leaves, with every edge matrix in $\mathcal M$ or in the long-branch class $\mathcal S_\epsilon(\mathcal M)$, $\mathcal M$ *strongly* reconstructible from rows ($RM\notin\overline{\mathcal M}$) and the long-branch class *strongly* sympathetic (a ball around each $RM$ misses $\mathcal M$). Assume also that each $P^{uv}$ has a unique logarithm $Q^{uv}=\log P^{uv}$ with non-negative off-diagonal entries and that $Q^{uv}$ (instead of $P^{uv}$) is strand-symmetric. Then the maximum likelihood estimator of topology, root distribution and rate matrices, in continuous time, is strongly consistent as the number of independent sites grows.

## Expansion

Consistency follows from identifiability via a Wald-type argument for finite sample spaces with a compact parameter closure; the strong versions of the conditions keep the parameter set away from its non-identifiable boundary.

## Depends on

- [Continuous-time full model identifiability](continuous-time-full-model-identifiability.md)
- [Discrete-time maximum likelihood is consistent](discrete-time-maximum-likelihood-is-consistent.md)

## Proof depends on

- [Uniform law of large numbers for the log-likelihood](../../gtr-identifiability-and-estimation/consistency-of-the-gtr-maximum-likelihood-estima/ae-tendsto-uniformly-log-lik-empirical-f.md)
- [Wald's argmax theorem](../../gtr-identifiability-and-estimation/consistency-of-the-gtr-maximum-likelihood-estima/tendsto-inf-dist-of-tendsto-uniformly.md)

## Sources

- Benjamin D. Kaehler, "Full Reconstruction of Non-Stationary Strand-Symmetric Models on Rooted Phylogenies", arXiv:1610.05057 (2016), Section 4, Theorem 4.2, <https://doi.org/10.48550/arXiv.1610.05057>.
