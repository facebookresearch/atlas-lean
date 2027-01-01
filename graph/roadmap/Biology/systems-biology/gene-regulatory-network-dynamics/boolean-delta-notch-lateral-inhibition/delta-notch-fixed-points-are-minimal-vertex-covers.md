# Delta–Notch fixed points are minimal vertex covers

Let $\mathcal G$ be a finite simple undirected graph on the cells $C=\{1,\dots,L\}$ and let $\mathcal S(i)$ be the neighbours of $i$. Write $\mathbb B=\{0,1\}$. The **Boolean Delta–Notch system** $F:\mathbb B^{2L}\to\mathbb B^{2L}$ on states $(n,d)$ (Notch and Delta levels) is

$$F_i(n,d)=\bigvee_{j\in\mathcal S(i)}d_j,\qquad F_{i+L}(n,d)=\bar n_i\qquad(i\in C),$$

updated asynchronously (one component at a time). An empty disjunction is $0$. Eliminating the Delta variables gives the reduced OR–NOT network $N:\mathbb B^L\to\mathbb B^L$,

$$N_i(n)=\bigvee_{j\in\mathcal S(i)}\bar n_j=\overline{\textstyle\bigwedge_{j\in\mathcal S(i)}n_j}.$$

**Elimination lemma.** For $f:\mathbb B^r\to\mathbb B^r$ with $r\ge 1$, suppose the last output is independent of the last input: $f_r(x,0)=f_r(x,1)$ for all $x\in\mathbb B^{r-1}$. Put $e(x)=(x,f_r(x,0))$ and $\tilde f_i(x)=f_i(e(x))$ for $i<r$. Tonello and Siebert (2020, Theorem 2.1) state that $x$ is fixed by $\tilde f$ if and only if $e(x)$ is fixed by $f$, and that if $y$ is reachable from $x$ for $\tilde f$, then $e(y)$ is reachable from $e(x)$ for $f$. Reachability allows zero or more steps, each changing one bit to its prescribed value.

**Theorem.** Tonello and Siebert (2020, Theorem 3.1) state that a state $n$ is fixed by $N$ exactly when $Q=\{i:n_i=1\}$ is an inclusion-minimal vertex cover of $\mathcal G$. They identify the fixed points of $F$ as exactly the pairs $(n,\bar n)$ for these $n$. In their description, the primary-fate cells (high Delta, low Notch) form the independent set $C\setminus Q$; the secondary-fate cells form $Q$.

**Threshold variant.** Let $k$ be a nonnegative integer. In the full system, Notch in cell $i$ turns on exactly when at least $k$ neighbours have high Delta; the reduced system uses $d=\bar n$. Tonello and Siebert (2020, Theorem 5.1) state that the same two fixed-point characterisations hold with the cover condition replaced by the following:

- $Q$ meets every edge $\{i\}\cup H$ of the hypergraph $\mathcal H(k)$, where $i\in C$ and $H$ ranges over the $k$-element subsets of $\mathcal S(i)$.
- For each $i\in Q$, $|\mathcal S(i)\cap Q|+k\le |\mathcal S(i)|$.

Such a $Q$ is called a $k$-minimal transversal. In this characterisation, the edges for $k=0$ are singletons, and a cell with fewer than $k$ neighbours cannot belong to $Q$. Tonello and Siebert also state that every asynchronous attractor of the reduced threshold system is a singleton fixed point. Here an attractor is a nonempty set equal to the set of states reachable from each of its members.

## Sources

- E. Tonello and H. Siebert, "Boolean analysis of lateral inhibition", Journal of Mathematical Biology 81(2) (2020) 463–486, <https://doi.org/10.1007/s00285-020-01515-9>, PMCID PMC7427764. Section 2.1, Theorem 2.1, Section 3 (Eq. for $N$, Theorem 3.1) and Theorem 5.1 (not read; unverified).
