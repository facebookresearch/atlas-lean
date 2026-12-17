# Seed-bank generators commute with restriction

Fix an integer $k\ge 2$ and real parameters $c,K>0$. For $m\in\{k,k+1\}$ let $E_m$ be the set of partitions of $\{1,\ldots,m\}$ with one active or dormant mark on each block. For distinct $\pi,\pi'\in E_m$, let $q_m(\pi,\pi')$ be the jump rate from $\pi$ to $\pi'$ in the seed-bank $m$-coalescent with intensity $c$ and relative seed-bank size $1/K$. Its generator acts on functions $g:E_m\to\mathbb R$ by $(Q_m g)(\pi)=\sum_{\pi'\in E_m,\;\pi'\ne\pi}q_m(\pi,\pi')[g(\pi')-g(\pi)]$. Define $r:E_{k+1}\to E_k$ by intersecting each block with $\{1,\ldots,k\}$, discarding empty intersections, and keeping the mark of each surviving block. Then $Q_{k+1}(f\circ r)(\pi)=(Q_k f)(r(\pi))$ for every $f:E_k\to\mathbb R$ and $\pi\in E_{k+1}$.

## Depends on

- [Seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md)

## Proof depends on

None.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, doi:10.1214/15-AAP1106, arXiv:1411.4747v3, Section 3.1, Definition 3.1, equation (3.1), and Remark 3.3.
