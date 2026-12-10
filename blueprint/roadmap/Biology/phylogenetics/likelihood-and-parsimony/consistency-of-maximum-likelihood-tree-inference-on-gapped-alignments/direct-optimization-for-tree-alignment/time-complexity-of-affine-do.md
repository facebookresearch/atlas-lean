# Time complexity of Affine-DO

Affine-DO is a variant of direct optimization (DO) for affine indel costs. It replaces the pairwise RAG alignment of DO by one with four dynamic-programming matrices. This page states how much time Affine-DO takes, in terms of the size of the tree, the length of the sequences and the size of the alphabet.

**Setting.** Let $T = (V,E)$ be a rooted binary tree, let $\Sigma$ be an alphabet containing an indel symbol, let $d$ be a distance on $\Sigma$, and let $\chi(v) \in \Sigma^*$ be the sequences at the leaves. Let $n$ be the maximum sequence length. Let $\Sigma_P = \mathcal P(\Sigma)\setminus\{\emptyset\}$. A reduced alignment graph (RAG) is a string $A \in \Sigma_P^*$. Let $d_P(X,Y) = \min_{x\in X, y\in Y} d(x,y)$. A block of $k$ consecutive indels costs $G(k) = a + bk$.

**Pairwise RAG alignment with four matrices.** For RAGs $A,B$ and sets $X,Y \in \Sigma_P$, let:

- $\mathrm{subst}(X,Y) = d_P(X\setminus\{\text{indel}\}, Y\setminus\{\text{indel}\})$;
- $\mathrm{diag}(X,Y) = 0$ if $\text{indel} \in X$ and $\text{indel} \in Y$, and $\infty$ otherwise;
- $\mathrm{go}(A,i) = 0$ if $\text{indel} \in A_i$ and either $i = 1$ or $\text{indel} \notin A_{i-1}$, and $a$ otherwise;
- $\mathrm{go}'(X,Y) = \mathrm{subst}(X,Y)$ if $\text{indel} \notin X$, and $\mathrm{subst}(X,Y) + a$ otherwise;
- $\mathrm{ge}(X) = 0$ if $\text{indel} \in X$, and $b$ otherwise.

Fill four matrices $g, \delta, v, h$ (the source calls $\delta$ "$d$") by

$$g[i,j] = \min\{g[i-1,j-1] + \mathrm{subst}(A_i,B_j),\ \delta[i-1,j-1] + \mathrm{subst}(A_i,B_j) + \mathrm{go}(A,i) + \mathrm{go}(B,j),\ v[i-1,j-1] + \mathrm{go}'(B_j,A_i),\ h[i-1,j-1] + \mathrm{go}'(A_i,B_j)\},$$

$$h[i,j] = \min\{h[i,j-1] + \mathrm{ge}(B_j),\ \delta[i,j-1] + \mathrm{ge}(B_j) + \mathrm{go}(B,j)\},$$

$$v[i,j] = \min\{v[i-1,j] + \mathrm{ge}(A_i),\ \delta[i-1,j] + \mathrm{ge}(A_i) + \mathrm{go}(A,i)\},$$

$$\delta[i,j] = \mathrm{diag}(A_i,B_j) + \min\{\delta[i-1,j-1],\ g[i-1,j-1] + \mathrm{go}(A,i) + \mathrm{go}(B,j)\},$$

with base cases $g[0,0] = 0$, $\delta[0,0] = \infty$, $v[0,0] = \mathrm{go}(A,1)$, $h[0,0] = \mathrm{go}(B,1)$; $g[0,j] = \delta[0,j] = v[0,j] = \infty$ and $h[0,j] = h[0,j-1] + \mathrm{ge}(B_j)$ for $1 \le j \le |B|$; $g[i,0] = \delta[i,0] = h[i,0] = \infty$ and $v[i,0] = v[i-1,0] + \mathrm{ge}(A_i)$ for $1 \le i \le |A|$. The RAG affine edit distance is $e^{\mathrm{aff}}_P(A,B) = \min\{g[|A|,|B|], \delta[|A|,|B|], v[|A|,|B|], h[|A|,|B|]\}$.

**Affine median RAG.** Follow the backtrack that yields $e^{\mathrm{aff}}_P(A,B)$ and choose aligned elements $X_k, Y_k$ at each step: in a $g$ step, closest non-indel elements of $A_i$ and $B_j$; in an $h$ step, $X_k = \text{indel}$ and $Y_k$ is indel if $\text{indel} \in B_j$, else an element of $B_j$; a $v$ step is symmetric; in a $\delta$ step, $X_k = Y_k = \text{indel}$. Build $M$ by prepending: nothing if both are indels; $\{\text{indel}\} \cup B_j$ if only $X_k$ is an indel; $\{\text{indel}\} \cup A_i$ if only $Y_k$ is an indel; otherwise the elements of $A_i$ and $B_j$ that realize $d(X_k,Y_k)$. Removing the positions equal to $\{\text{indel}\}$ gives $m^{\mathrm{aff}}_P(A,B)$.

**Affine-DO.** Affine-DO assigns to each leaf $v$ its leaf sequence $S(v)$, and $S(v) = m^{\mathrm{aff}}_P(U,W)$ to an internal vertex with children $u,w$, where $U,W$ is the alignment of $S(u),S(w)$ found by the backtrack. It returns $\sum_{v \text{ internal}} e^{\mathrm{aff}}_P(S(u),S(w))$. This is direct optimization with $m_P$ replaced by $m^{\mathrm{aff}}_P$ and $e_P$ replaced by $e^{\mathrm{aff}}_P$. The alphabet is small when $d_P$ and $m^{\mathrm{aff}}_P$ on $\Sigma_P$ can be precomputed in a lookup table, as for DNA (four nucleotides and an indel).

**Theorem.** Affine-DO on the tree $T = (V,E)$ with leaf sequences over $\Sigma$ runs with the same time complexity as direct optimization: $O(n^2|V|)$ time for small alphabets ($O(n^2|V||\Sigma|)$ otherwise), with $n$ the maximum sequence length.

## Depends on

- [Running time of direct optimization](running-time-of-direct-optimization.md)

## Proof depends on

- [Running time of direct optimization](running-time-of-direct-optimization.md)

## Sources

- A. Varón, W. C. Wheeler, "The tree alignment problem", BMC Bioinformatics 13:293 (2012), Theorem 4, <https://doi.org/10.1186/1471-2105-13-293>, PMCID PMC3605350.
