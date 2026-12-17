# Lossy reachability for binary branching VASS is Tower-hard

The following decision problem is $\mathrm{Tower}$-hard under elementary-time many-one reductions. The input is a binary branching VASS of dimension $d$ with state set $Q$, a root state $q_r\in Q$, and a subset $L\subseteq Q$. The dimension $d$ is part of the input, and the integer entries of unary displacements are encoded in binary. Decide whether there exists a deduction tree rooted at $(q_r,\mathbf 0)$ with zero-vector leaves in $L$ when the given rules are supplemented by loss steps. A loss step goes from $(q,v)$ to $(q,v-e_i)$ for any coordinate $1\le i\le d$ with $v_i>0$, where $e_i$ is the vector with a one in coordinate $i$ and zeros elsewhere. For $k,m\in\mathbb N$, define $2_0(m)=m$ and $2_{k+1}(m)=2^{2_k(m)}$, and put $t(k)=2_k(1)$. Call $e:\mathbb N\to\mathbb N$ an elementary growth bound if $e(n)\le 2_c(n)$ for some fixed $c\in\mathbb N$ and all sufficiently large $n$. The class $\mathrm{Tower}$ consists of problems decidable in deterministic time $O(t(e(n)))$ for some elementary growth bound $e$, with $n$ the input length. An elementary-time many-one reduction is a deterministic algorithm that maps each input to a single instance with the same yes-or-no answer in time $O(2_c(n))$ for some fixed $c\in\mathbb N$.

## Depends on

- [Deduction trees for binary branching VASS](binary-bvass-deduction-trees.md)

## Proof depends on

- [Lossy binary BVASS reachability is equivalent to leaf coverability](lossy-bvass-leaf-coverability.md)

## Sources

- R. Lazić and S. Schmitz, "Non-Elementary Complexities for Branching VASS, MELL, and Extensions", ACM Transactions on Computational Logic 16(3), article 20 (2015), arXiv:1401.6785v3, Sections 3.4.1–3.4.2 and Theorem 6.2, pp. 25–27 of the arXiv version.
