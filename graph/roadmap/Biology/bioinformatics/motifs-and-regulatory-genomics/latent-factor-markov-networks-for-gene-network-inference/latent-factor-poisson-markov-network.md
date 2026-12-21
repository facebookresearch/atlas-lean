# Latent-factor Poisson neighbourhood regression

Let $X = (X_1, \dots, X_p)$ be the expression levels of $p$ genes and $G = (V, E)$ an undirected graph on $V = \{1, \dots, p\}$. A distribution of $X$ is **Markov** with respect to $G$ if $X_s$ and $X_t$ are conditionally independent given all other variables whenever $\{s, t\} \notin E$. **Neighbourhood estimation** estimates the neighbourhood $N(s) = \{t : \{s, t\} \in E\}$ of each node $s$ by a regression of $X_s$ on the other variables and takes $\hat E = \bigcup_{s} \{(s, t) : t \in \hat N(s)\}$.

**Latent-factor Poisson neighbourhood model.** Fix a rank $r$. Each gene $s$ has a latent factor $u_s \in \mathbb{R}^r$ (its membership in $r$ latent components), and $W \in \mathbb{R}^{r \times r}$ encodes interactions between components. For each gene $s$, fix a real intercept $\theta_s$. For each vector of nonnegative integer counts at the other genes, specify a separate Poisson law for $X_s$:

$$X_s \mid X_{V \setminus s} \sim \mathrm{Poisson}\Big(\exp\big\{\theta_s + \textstyle\sum_{t \ne s} \theta_{st} X_t\big\}\Big), \qquad \theta_{st} = u_s^{\top} W^{\top} W u_t .$$

The weights $\theta_{st}$ are given by the same formula for all $s$ and $t$, the diagonal $\theta_{ss} = u_s^{\top} W^{\top} W u_s$ included; only those with $t \ne s$ enter the regressions. The estimated neighbourhood is $\hat N(s) = \{t \ne s : \hat u_s^{\top} \hat W^{\top} \hat W \hat u_t \ne 0\}$. For $n\ge1$ observed count vectors $x^{(1)},\dots,x^{(n)}$ and penalty weight $\alpha\ge0$, fit $U,W$ with the intercepts fixed by minimizing the following nodewise objective:

$$\min_{U, W}\ \sum_{s \in V} \ell_s(U, W) + \alpha\big(\mathrm{Reg}(U) + \mathrm{Reg}(W)\big), \qquad \ell_s = -\frac{1}{n}\sum_{i=1}^n \log P\big(X_s = x_s^{(i)} \mid X_{V\setminus s} = x_{V \setminus s}^{(i)}\big),$$

where $U = [u_1, \dots, u_p]$, $P(X_s = \cdot \mid X_{V\setminus s})$ is the Poisson law above, and $\mathrm{Reg}$ is the elastic-net penalty summed over the columns $a_1, a_2, \dots$ of a matrix,

$$\mathrm{Reg}(A) = \sum_j \Big(\frac{1-\lambda}{2}\,\lVert a_j\rVert_2^2 + \lambda\,\lVert a_j\rVert_1\Big).$$

Here $\lambda\in[0,1]$ is the mixing weight. Read literally, the penalty display in Žitnik and Zupan, Section 3.4 after Eq. (8), squares $\lVert U\rVert_{2,1}$, which the source defines as $\sum_s \lVert u_s\rVert_2^2$, and so would give the square of a sum of squared column norms; the page keeps the unsquared sum, which makes $\mathrm{Reg}$ an elastic-net penalty in the sense of Zou and Hastie (2005, Section 2.1), a weighted combination of the squared $2$-norm and the $1$-norm.

## Remarks

Results about the model are stated on pages of their own:

- [Gram form of the latent-factor Poisson edge weights](../latent-factor-markov-networks-for-gene-networks/edge-weights-gram.md): $\Theta = (\theta_{st})$ equals $(WU)^{\top}(WU)$, symmetric, positive semidefinite and of rank at most $r$;
- [Poisson node laws of the latent-factor model](../latent-factor-markov-networks-for-gene-networks/node-law-poisson.md) and [Nodewise Poisson losses of the latent-factor model](../latent-factor-markov-networks-for-gene-networks/objective-eq.md), which writes the objective as a sum of univariate Poisson regression losses;
- [Symmetry of the latent-factor Poisson network estimate](../latent-factor-markov-networks-for-gene-networks/edge-set-symm.md);
- [Joint law of the latent-factor Poisson model](../latent-factor-markov-networks-for-gene-networks/latent-poisson-joint.md): the node laws are the conditionals of a joint law exactly when $\theta_{st} \le 0$ for all $s \ne t$;
- [Markov graph of the latent-factor Poisson model](../latent-factor-markov-networks-for-gene-networks/latent-poisson-markov-graph.md);
- [Positive edge weights in the latent-factor Poisson model](../latent-factor-markov-networks-for-gene-networks/latent-poisson-positive-weights.md), with the two-gene example.

The source's claims beyond the statement above. Žitnik and Zupan (§3.1.3, Eq. (3)) draw on Yang et al. (§2, Prop. 2). Suppose each node conditional has log density of the form $\eta_s B(X_s)+C(X_s)$ up to its normalising term, where $\eta_s$ depends only on the neighbours of $s$. If the joint law factors over cliques of size at most $k$, its log density up to a constant is a sum of the base terms $C(X_s)$ and terms $\theta_A\prod_{s\in A}B(X_s)$, one for each nonempty clique $A$ of at most $k$ vertices (Yang et al., Eqs. (4) and (7)).

## Sources

- M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions", Bioinformatics 31(12) (2015), i230–i239, Section 3.1 (Markov networks, exponential family, Eqs. (1)–(3)), Section 3.2 (Eqs. (4)–(5)), Sections 3.3–3.4 (Eqs. (6)–(9)), <https://doi.org/10.1093/bioinformatics/btv258> (PMC4542780).
- E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", Advances in Neural Information Processing Systems 25 (2012), Section 2, Proposition 2 and Eqs. (4)–(7).
- H. Zou and T. Hastie, "Regularization and variable selection via the elastic net", Journal of the Royal Statistical Society, Series B 67(2) (2005), 301–320, Section 2.1, Eqs. (3)–(5).
