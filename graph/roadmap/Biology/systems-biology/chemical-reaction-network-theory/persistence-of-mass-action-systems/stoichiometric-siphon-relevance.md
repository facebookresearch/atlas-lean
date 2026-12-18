# Stoichiometric relevance of a siphon

Let $G$ be a finite directed reaction graph without isolated vertices, on $s\ge 1$ species indexed by $[s]=\{1,\ldots,s\}$. Its vertices are complexes with exponent vectors $y_i\in\mathbb Z_{\ge 0}^s$ for $1\le i\le n$, where $n\ge 1$. Let $Z\subseteq[s]$ be a [siphon](siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md) of $G$. The stoichiometric subspace $L$ is the real span of $y_j-y_i$ over the reactions $i\to j$. For $x\in\mathbb R_{>0}^s$, the compatibility polyhedron is $P_x=(x+L)\cap\mathbb R_{\ge 0}^s$. Given $\Omega\subseteq\mathbb R_{>0}^s$, the siphon $Z$ is $\Omega$-relevant if there exist $x\in\Omega$ and $z\in P_x$ with $z_i=0$ for every $i\in Z$. For a single positive initial condition $c^{(0)}$, $c^{(0)}$-relevance means $\{c^{(0)}\}$-relevance; relevance without a qualifier means $\mathbb R_{>0}^s$-relevance.

## Depends on

- [Is Siphon](siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md)

## Proof depends on

None.

## Sources

- A. Shiu and B. Sturmfels, "Siphons in chemical reaction networks", Bulletin of Mathematical Biology 72 (2010), 1448–1463, arXiv:0904.4529v2, Section 2, equation (3), and Section 3, arXiv pp. 7–8 (relevance definitions).
