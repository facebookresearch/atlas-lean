# Restricting permutation Wordle to an ordered subset preserves the solve time

Let $I$ be
an $m$-element subset of $\{0,\ldots,n-1\}$ and identify $\{0,\ldots,m-1\}$ with $I$ in increasing
order. Let $S,T$ be strategies with $S[k]=T[k]$ for all $0\le k\le m$. For a permutation $\pi$ of
$\{0,\ldots,m-1\}$, let $\widetilde\pi$ act by $\pi$ on $I$ under this identification and fix every
position outside $I$. For every $r\in\mathbb N$, $S$ solves $\widetilde\pi$ in exactly $r$ guesses
if and only if $T$ solves $\pi$ in exactly $r$ guesses.
