# Order of growth of the minimal largest imbalance of a two-colouring, as a statement

For $n \ge 1$, let $H(n)$ be the minimum, over all colourings $f$ of the pairs $x < y$ of
$\{1,\dots,n\}$ with values $f(x,y) \in \{-1, 1\}$, of the largest imbalance
$\bigl|\sum_{x,y \in X,\ x\lt y} f(x,y)\bigr|$ of a subset $X \subseteq \{1,\dots,n\}$.
The statement is that $H(n) = \Theta(n^{3/2})$ as $n \to \infty$: there are constants $C$ and $C'$
with $H(n) \le C\,n^{3/2}$ and $n^{3/2} \le C'\,H(n)$ for all sufficiently large $n$.

This page records the statement as a proposition. Its resolution: [Theta Growth
holds](theta-growth-holds.md).
