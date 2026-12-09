# Base-b decomposition commutes with Ajtai commitments

For any natural `$q,j,m,n,k$`, let `$R=\mathbb Z[X]/(X^{2^j}+1)$` and `$R_q=(\mathbb Z/q\mathbb Z)[X]/(X^{2^j}+1)$`, taking `$R_0=R$`. For odd `$b\ge 3$` and `$w\in R_q^{m}$` with `$\|w\|_\infty< b^{k}/2$`, where the norm uses centered integral coefficient representatives and division is over `$\mathbb R$`, there are unique `$w_0,\dots,w_{k-1}\in R^{m}$` with balanced coefficients, `$\|w_i\|_\infty\le (b-1)/2$`, and `$\operatorname{lift}(w)=\sum_{i=0}^{k-1}b^{i}w_i$` in `$R^m$`. Writing `$\overline{w_i}$` for coefficientwise reduction into `$R_q^m$`, this gives `$w=\sum_{i=0}^{k-1}b^{i}\overline{w_i}$` and `$\|\overline{w_i}\|_\infty\le(b-1)/2$`.

For a linear commitment `$\mathsf{Com}(w)=Aw$`, with `$A\in R_q^{n\times m}$`, this gives `$\mathsf{Com}(w)=\sum_ib^{i}\mathsf{Com}(\overline{w_i})$`, so a verifier holding `$\mathsf{Com}(w)$` and arbitrary claimed digit commitments `$C_0,\dots,C_{k-1}\in R_q^n$` checks consistency with `$k$` scalar multiplications of commitment vectors. Precisely, define the counted Horner computation by `$H([])=(0,0)$` and `$H(C::L)=(C+bH(L)_1,H(L)_2+1)$`. Then `$H([C_0,\dots,C_{k-1}])=(\sum_i b^iC_i,k)$`, and its first component equals `$\mathsf{Com}(w)$` if and only if `$\sum_i b^i(C_i-\mathsf{Com}(\overline{w_i}))=0$`. Each counted scalar multiplication multiplies all `$n$` components by a ring scalar, including multiplication of the initial zero; additions and the final equality comparison are uncharged.

Decomposition replaces one large-norm instance by `$k$` small-norm instances whose linear claims (evaluations of multilinear extensions) recombine with the same powers of `$b$`. For every injection `$\iota:\{0,\dots,m-1\}\hookrightarrow\{0,1\}^{\ell}$`, zero-pad the unoccupied Boolean-cube entries and define `$\widetilde w(X)=\sum_{a=0}^{m-1}w_a\prod_{t=0}^{\ell-1}(\iota(a)_tX_t+(1-\iota(a)_t)(1-X_t))$`. For every `$r\in R_q^\ell$`, `$\widetilde w(r)=\sum_{i=0}^{k-1}b^i\widetilde{\overline{w_i}}(r)$`.

## Expansion

Statement prerequisites:

- [Strong sampling sets of short challenges in power-of-two cyclotomic rings](short-challenge-sets.md)

Proof prerequisites:

- [Relaxed binding of Ajtai commitments with challenge-difference openings](ajtai-relaxed-binding.md)

## Sources

- Dan Boneh, Binyi Chen, "LatticeFold: A Lattice-based Folding Scheme and its Applications to Succinct Proof Systems", ASIACRYPT (2025), IACR ePrint 2024/257.
