# Common knowledge on histories with perfect recall

In an iCGS $G$ with players $I$, a history is a finite run

$$
h=x_0 a^0 x_1\cdots a^{n-1}x_n,\qquad n\ge 0,
$$

where $(x_j,a^j,x_{j+1})\in T$ for $0\le j<n$. Write $H_G$ for the set of histories and $\operatorname{last}(h)=x_n$. Each state alone is a history. The history at which the game starts is the singleton $s_0$.

For $i\in I$, two histories satisfy $h\sim_i k$ exactly when they have the same number of steps and both of the following hold, writing $y_j,b^j$ for the states and joint actions of $k$:

- $x_j\sim_i y_j$ for $0\le j\le n$, using the state relation of player $i$;
- $a_i^j=b_i^j$ for $0\le j<n$.

For a coalition $A\subseteq I$, the common knowledge neighbourhood of $h$ is

$$
C_A^G(h)=\{k\in H_G:(k,h)\in (\textstyle\bigcup_{i\in A}\sim_i)^+\}.
$$

Here $+$ denotes positive transitive closure: $k\in C_A^G(h)$ exactly when there are an integer $m\ge 1$ and histories $k=h_0,h_1,\ldots,h_m=h$ such that for every $0\le j<m$ some $i\in A$ satisfies $h_j\sim_i h_{j+1}$. The player may vary from step to step. For the empty coalition the neighbourhood is empty.

## Depends on

- [Concurrent games with imperfect information and protocols](imperfect-information-concurrent-games.md)

## Proof depends on

None.

## Sources

- F. Belardinelli, C. Dima, V. Malvone and F. Tiplea, *A Hennessy-Milner Theorem for ATL with Imperfect Information*, Proceedings of the 35th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2020), pp. 181–194, [doi:10.1145/3373718.3394784](https://doi.org/10.1145/3373718.3394784) (not read; unverified).
- Locators from [arXiv:2006.15000v1](https://arxiv.org/pdf/2006.15000v1) (2020), which was read: §2, Definition 2 and the discussions of runs and epistemic neighbourhoods, PDF pp. 4–5.
