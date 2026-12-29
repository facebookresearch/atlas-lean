# Information limit for community recovery from local pairwise measurements

**Model.** Each of $n$ vertices carries an unknown binary label $X_i\in\{0,1\}$ (in haplotype phasing: which parental chromosome carries the minor allele at SNP $i$). A measurement graph $\mathcal G$ specifies which pairs can be measured; for each edge $(i,j)$ of $\mathcal G$ an independent $\mathrm{Poisson}(\lambda)$ number of measurements is taken, so that $m=\lambda|E(\mathcal G)|$ is the expected total number of measurements, and each measurement returns $X_i\oplus X_j$ flipped independently with probability $\theta\in(0,\tfrac12)$. In the **ring** $\mathcal R_r$ with locality radius $r$, vertices sit on a cycle and $i\sim j$ iff their cyclic distance is at most $r$ (reads only link nearby SNPs). Exact recovery means outputting $X$ up to a global flip. The error probability of an estimator $\psi$ is the worst case over labellings, $P_e(\psi)=\max_{X\in\{0,1\}^n}\mathbb P\{\psi(Y)\notin\{X,X\oplus1\}\}$, where $Y$ is the set of measurements. Let $\mathrm{KL}(0.5\,\|\,\theta)$ be the Kullback–Leibler divergence between Bernoulli($0.5$) and Bernoulli($\theta$).

**Theorem (rings).** Fix $\theta$ and $\epsilon>0$ and set

$$m^*=\frac{n\log n}{2\left(1-e^{-\mathrm{KL}(0.5\|\theta)}\right)}.$$

If $m\ge(1+\epsilon)m^*$, two nearly linear-time spectral-plus-local-refinement algorithms recover $X$ exactly with probability tending to one (within $O(\log n)$ refinement iterations), provided $r\gtrsim\log^3 n$ (for the expansion-based algorithm) or $r\ge n^{\delta}$ for some $\delta>0$ (for the stitching algorithm). Conversely, if $m<(1-\epsilon)m^*$, then $P_e(\psi)\to1$ for every algorithm $\psi$, i.e. $\max_X\mathbb P(\text{failure})\to1$. This is a worst-case statement: it does not say that every algorithm fails at every labelling (a constant guess succeeds at its own labelling).

**Other locality structures.** The same sharp threshold, in the same sense (achievability as above, converse for the worst-case error $P_e$), holds with

$$m^*=\frac{\max\{\tfrac12,\beta\}\,n\log n}{1-e^{-\mathrm{KL}(0.5\|\theta)}}\quad\text{(lines, } r=n^\beta,\ 0<\beta<1),\qquad m^*=\frac{\max\{\tfrac12,4\beta\}\,n\log n}{1-e^{-\mathrm{KL}(0.5\|\theta)}}\quad\text{(grids, } r=n^\beta,\ 0<\beta<\tfrac12),$$

where for grids the achievability is stated here only for $\tfrac16\le\beta<\tfrac12$; the source states it for $0<\beta<\tfrac12$.

**$L$-wise measurements.** Fix $L\ge2$ and $p\in(0,\tfrac12)$. Let $\mathcal G$ be a hypergraph on the vertices of the ring $\mathcal R_r$ in which every hyperedge has $L$ vertices that are pairwise adjacent in $\mathcal R_r$ (linked reads covering $L$ nearby SNPs). On each hyperedge $e=(i_1,\dots,i_L)$ an independent $\mathrm{Poisson}(\lambda)$ number of samples is taken, $m=\lambda|E(\mathcal G)|$, and, given that number, each sample is an independent copy of

$$Y_e=\begin{cases}(Z_{i_1},\dots,Z_{i_L})&\text{with probability }\tfrac12,\\(Z_{i_1}\oplus1,\dots,Z_{i_L}\oplus1)&\text{otherwise,}\end{cases}$$

where, independently for each vertex and each sample, $Z_i=X_i$ with probability $1-p$ and $Z_i=X_i\oplus1$ otherwise. So every sample carries its own random global flip and reveals only the relative labels of its $L$ vertices. Under this model the ring theorem holds (with the source's Algorithms 4 and 5, which split each sample into pairwise parities and use a local maximum-likelihood rule) with $m^*=\frac{n\log n}{L(1-e^{-D(P_0,P_1)})}$, where $D$ is the Chernoff information between $P_0=(1-p)\,\mathrm{Bin}(L-1,p)+p\,\mathrm{Bin}(L-1,1-p)$ and $P_1=p\,\mathrm{Bin}(L-1,p)+(1-p)\,\mathrm{Bin}(L-1,1-p)$. For $L=2$ this is $\mathrm{KL}(0.5\,\|\,\theta)$ with $\theta=2p(1-p)$, the pairwise case. The random flip matters: without it a pair would give the two vertex readings separately, and the exponent would be $-\log(2\sqrt{p(1-p)})$ rather than $-\log(2\sqrt{\theta(1-\theta)})$.

## Expansion

The converse bounds the worst-case error from below by the error under a uniformly random labelling, for which maximum likelihood is optimal, and is then a local argument: maximum likelihood fails as soon as some vertex has more of its measurements corrupted than not, and the probability that a vertex whose number of incident measurements is Poisson with mean $d$ is in this state is about $e^{-d(1-e^{-\mathrm{KL}(0.5\|\theta)})}$ to leading exponential order (for a vertex with a fixed number $d$ of measurements, the error exponent is instead $d\,\mathrm{KL}(0.5\|\theta)$); a union over $n$ roughly independent vertices gives the $n\log n$ scaling, with the max-terms for lines and grids reflecting boundary vertices that have fewer neighbors. Achievability first recovers a small core by spectral methods, propagates labels along the local graph with majority votes, and then runs iterative majority refinement, which contracts the number of errors in every neighborhood by half per round.

## Sources

- Yuxin Chen, Govinda Kamath, Changho Suh, David Tse, "Community Recovery in Graphs with Locality", ICML 2016, PMLR 48 (sampling model of §2.1 and the theorems for rings, lines and grids); preprint arXiv:1602.03828 (2016), Theorems 1–2, Section 4.2 (the $L$-wise model (13)–(14)) and Theorem 5, <https://doi.org/10.48550/arXiv.1602.03828>.
