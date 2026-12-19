# Optimal sequential offers to finite-parameter triangular buyers

One item is for sale to a positive integer number $n$ of buyers with independent values $X_i\sim\mathrm{TRI}(v_i,q_i)$ for $1\le i\le n$, indexed so that $v_1\ge\cdots\ge v_n>0$. A buyer of value $x$ who receives the item with probability $a$ and pays an expected amount $t$ has expected utility $xa-t$. Let $\mathrm{OPT}$ be the supremum of expected seller revenue over direct mechanisms that allocate the item to at most one buyer and in which, at each value in a buyer's support, truthful reporting maximizes that buyer's expected utility and yields nonnegative expected utility. These expectations average over the other buyers' values, reported truthfully, and the mechanism's randomization.

Let $\mathrm{SPM}$ be the supremum of expected seller revenue over all permutations of the $n$ buyers and all choices of a nonnegative take-it-or-leave-it price for each buyer. The seller makes offers in the chosen order and stops at the first buyer whose value is at least their offered price. That buyer receives the item and pays the offered price. If no buyer accepts, the item remains unsold and no payment is collected.

Offering $v_i$ to buyer $i$ in index order attains both suprema, and

$$
\mathrm{SPM}=\mathrm{OPT}=\sum_{i=1}^{n} v_iq_i\prod_{j=1}^{i-1}(1-q_j),
$$

where the empty product is $1$.

## Depends on

- [Finite-parameter triangular value distribution](finite-triangular-value-distribution.md)

## Proof depends on

- [Triangular Virtual Law](simple-versus-optimal-mechanisms/triangular-virtual-law.md)

## Sources

- Yaonan Jin, Pinyan Lu, Zhihao Gavin Tang and Tao Xiao, *Tight Revenue Gaps among Simple Mechanisms*, SIAM Journal on Computing, doi:10.1137/19M126178X; arXiv:1804.00480v2 (2020), §2.2, Lemma 1 and Remark 1, pp. 6–7; Appendix B.
