# Stacking columns reduces matrix powering to fixed-order vector reachability

Let $d,k\ge 1$ be integers and let $A_1,\ldots,A_k,B$ be invertible rational $d\times d$ matrices. For each $1\le i\le k$, form the block diagonal matrix $M_i$ with $d$ diagonal copies of $A_i$ and zero off-diagonal blocks. Write $e_j$ for the $j$-th coordinate column vector in $\mathbb Q^d$, for $1\le j\le d$. Form $x\in\mathbb Q^{d^2}$ by stacking $e_1,\ldots,e_d$ in that order, and form $y\in\mathbb Q^{d^2}$ by stacking $Be_1,\ldots,Be_d$ in the same order. The fixed-order vector reachability instance $(M_1,\ldots,M_k,x,y)$ is a yes-instance if and only if $A_1^{n_1}\cdots A_k^{n_k}=B$ for some nonzero integers $n_1,\ldots,n_k$, with the factors in the displayed order and negative powers taken using inverses.

## Depends on

- [Fixed-order vector reachability for invertible matrices](invertible-matrix-vector-reachability.md)

## Proof depends on

None.

## Sources

- Nathanaël Fijalkow, Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, "On the decidability of reachability in linear time-invariant systems", Proceedings of the 22nd ACM International Conference on Hybrid Systems: Computation and Control (HSCC 2019), ACM, 2019, pp. 77–86, doi:10.1145/3302504.3311796; arXiv:1802.06575v2, Appendix A, displayed column-stacking equivalence in the proof of Theorem A.3.
