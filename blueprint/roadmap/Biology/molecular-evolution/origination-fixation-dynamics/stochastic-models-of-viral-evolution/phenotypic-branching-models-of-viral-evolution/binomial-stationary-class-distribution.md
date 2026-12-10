# Binomial stationary class distribution

This page describes the long-run make-up, by replication class, of a viral population whose top replication class survives in the simple phenotypic branching model: how the particles spread over the replication capacities, and the mean capacity and phenotypic diversity of that spread.

**Model.** Viral particles are classified by their replication capacity $r \in \{0,1,\dots,R\}$, where $R$ is the maximal capacity. In each generation a particle of class $r$ produces exactly $r$ progeny. Independently, each copy suffers a deleterious effect with probability $d \in (0,1]$, becoming class $r-1$, or a neutral effect with probability $c = 1 - d$, staying in class $r$. Beneficial effects are neglected. Class-$0$ particles leave no progeny. The population $\mathbf Z_n = (Z_n^0,\dots,Z_n^R)$, with $Z_n^r$ the number of class-$r$ particles in generation $n$, is a decomposable multitype Galton–Watson process. Its mean matrix $\mathbf M$, with entries $M_{ij} = \mathbb E(Z_1^i \mid Z_0^j = 1)$, the expected number of class-$i$ offspring of one class-$j$ particle, is triangular with eigenvalues

$$\lambda_r = r(1-d), \qquad r = 0,\dots,R,$$

so the Malthusian parameter, the spectral radius $\varrho(\mathbf M)$, is $m = \varrho(\mathbf M) = R(1-d)$.

**Notation.** The relative frequency of class $k$ in generation $n$ is $Z_n^k / (Z_n^0 + \dots + Z_n^R)$. Started from one particle of class $r$, the *class-$r$ lineage* consists of the class-$r$ particles descended from it; their numbers $Z_n^r$ form a single-type Galton–Watson process in which each particle has a $\mathrm{Bin}(r,1-d)$ number of class-$r$ offspring (the number of successes in $r$ independent trials of success probability $1-d$), with mean $\lambda_r = r(1-d)$. The lineage *never dies out* when $Z_n^r > 0$ for every $n$. The process started in class $r$ is supercritical when $r(1-d) > 1$ (the lineage then never dies out with positive probability) and subcritical when $r(1-d) < 1$ (it then dies out almost surely). Here $\binom Rk = R!/(k!(R-k)!)$ is the binomial coefficient. The asymptotic mean replication capacity and the phenotypic diversity are the mean $\sum_k k u_k$ and the variance $\sum_k k^2 u_k - (\sum_k k u_k)^2$ of the class index $k$ under the distribution $(u_0,\dots,u_R)$.

**Theorem.** In the supercritical case $R(1-d) > 1$, started with one particle of class $R$ and conditioned on the event that the class-$R$ lineage never dies out, the relative class frequencies converge almost surely to the binomial distribution

$$u_k = \binom Rk(1-d)^kd^{R-k}, \qquad k = 0,\dots,R .$$

Hence the asymptotic mean replication capacity is $R(1-d)$ and the phenotypic diversity (variance) is $Rd(1-d)$. Starting from a single particle of class $r$ with $r(1-d) > 1$ and conditioning on the event that the class-$r$ lineage never dies out gives the analogous stationary state with $R$ replaced by $r$. Classes $0$ and $1$ are always subcritical, since $d > 0$.

## Expansion

Since a class-$r$ particle has $r$ offspring, of which a $\mathrm{Bin}(r, 1-d)$ number stay in class $r$, the mean matrix has $M_{rr} = r(1-d)$ on the diagonal and $M_{r,r-1} = rd$ below it. The generalized Kesten–Stigum theorem gives convergence of $\mathbf Z_n/m^n$ to $W\mathbf u$, with $W$ a scalar random variable and $\mathbf u$ the right eigenvector for $\lambda_R$; the event $W > 0$ is, up to a null event, the event that the class-$R$ lineage never dies out, and on it dividing by the total population size removes the scalar $W$. Solving the triangular eigen-system yields binomial coefficients, because each copy independently keeps its class with probability $1-d$.

## Sources

- Fernando Antoneli, Francisco Bosco, Diogo Castro, Luiz Mario Janini, "Viral Evolution and Adaptation as a Multivariate Branching Process", in *BIOMAT 2012* (2013), 217–243, <https://doi.org/10.1142/9789814520829_0013>; preprint arXiv:1110.3368, <https://doi.org/10.48550/arXiv.1110.3368>. Numbering of the arXiv version: Section "The Simple Phenotypic Model", Theorem 3.2.
