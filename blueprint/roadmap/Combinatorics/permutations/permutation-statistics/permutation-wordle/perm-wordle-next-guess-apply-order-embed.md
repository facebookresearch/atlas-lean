# One round on the ordered incorrect positions

Let $S$ be a permutation Wordle strategy,
$\pi$ a secret permutation of $\{0,\ldots,n-1\}$, and $g$ a current guess. If an increasing map $e$
from $\{0,\ldots,m-1\}$ enumerates exactly the positions where $g$ disagrees with $\pi$, then the
next guess has value $g(e(S[m]^{-1}(j)))$ at position $e(j)$ for every $0\le j\lt m$.
