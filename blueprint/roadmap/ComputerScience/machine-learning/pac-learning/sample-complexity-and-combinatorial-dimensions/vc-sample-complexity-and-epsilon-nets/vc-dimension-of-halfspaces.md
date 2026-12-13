# VC dimension of halfspaces

Let $X$ be a set and $F$ a vector subspace of the real functions $\mathbb{R}^X$, and let $\mathcal{P}_F = \{x \mapsto [f(x) > 0] : f \in F\}$ be the class of sets on which some $f \in F$ is positive. Then, in $\mathbb{N} \cup \{\infty\}$, $\mathrm{VCdim}(\mathcal{P}_F) = \dim F$ when $F$ is finite-dimensional and $\mathrm{VCdim}(\mathcal{P}_F) = \infty$ otherwise. Moreover:

1. homogeneous halfspaces $x \mapsto [\langle w, x\rangle > 0]$, $w \in \mathbb{R}^d$, on $\mathbb{R}^d$ have VC dimension $d$ (the standard basis is shattered);
2. affine halfspaces $x \mapsto [\langle w, x\rangle + b > 0]$, $(w, b) \in \mathbb{R}^{d+1}$, have VC dimension $d+1$ (the origin and the standard basis are shattered);
3. for every linear map $\Phi : V \to \mathbb{R}^X$ from a finite-dimensional real vector space $V$, the class $\{x \mapsto [\Phi(v)(x) > 0] : v \in V\}$ equals $\mathcal{P}_{\Phi(V)}$, it has finite VC dimension $\dim \Phi(V) \le \dim V$, and it shatters no finite set of more than $\dim \Phi(V)$ points; if, for points $x_1, \dots, x_n$ with $n = \dim V$, evaluation $v \mapsto (\Phi(v)(x_j))_{j=1}^n$ is onto $\mathbb{R}^n$, then $\dim \Phi(V) = \dim V$, the VC dimension is $\dim V$, and $\{x_1, \dots, x_n\}$ is shattered.

## Expansion

Statement prerequisites:

- [The VC dimension is at most the size of the ground set](../../../../../Combinatorics/extremal-set-theory/vc-dim-le-card.md)

## Sources

- E. D. Sontag, "VC Dimension of Neural Networks", in C. M. Bishop (ed.), Neural Networks and Machine Learning, Springer, 1998, pp. 69-95, Section 2, equation (6), and Section 3, Theorem 1.
- S. Shalev-Shwartz and S. Ben-David, "Understanding Machine Learning: From Theory to Algorithms", Cambridge University Press, 2014, Section 9.1.3, Theorems 9.2 and 9.3.
