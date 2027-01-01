# Cantor cylinders select a prescribed output window

Let $E$ be the set of all codes $x_{t,h}$ of finitely supported binary tapes $t$ and head positions $h\in\mathbb Z$. Fix $k\in\mathbb Z$, an integer $N\ge 0$, and prescribed bits $b_n\in\{0,1\}$ for $k-N\le n\le k+N$. Put $L=\max\{j(n):k-N\le n\le k+N\}$. For each word $\epsilon=(\epsilon_1,\ldots,\epsilon_L)\in\{0,1\}^L$ satisfying $\epsilon_{j(n)}=b_n$ for all indices in the prescribed window, set $a_\epsilon=2\sum_{i=1}^L\epsilon_i3^{-i}$. The intervals $\tau_k([a_\epsilon,a_\epsilon+3^{-L}])$ for these words are pairwise disjoint and have rational endpoints. They select exactly the requested codes in the following sense:

$$
E\cap\bigcup_{\epsilon}\tau_k([a_\epsilon,a_\epsilon+3^{-L}])
=\{x_{t,k}:t_n=b_n\text{ for every }k-N\le n\le k+N\}.
$$

The union is over precisely the words satisfying the prescribed digit conditions. On the right-hand side of the display, $t$ ranges over all finitely supported two-sided binary tapes $t:\mathbb Z\to\{0,1\}$.

## Depends on

- [Cantor encoding of a binary tape and its head position](cantor-tape-and-head-encoding.md)

## Proof depends on

None.

## Sources

- E. Miranda and I. Ramos, "Two-dimensional billiards are Turing complete", Proceedings of the National Academy of Sciences of the United States of America 123 (2026), e2614500123, doi:10.1073/pnas.2614500123; arXiv:2512.19156v5, proof of Corollary 3, pp. 14–15, and appendix, Cantor block formulas, pp. 17–18.
