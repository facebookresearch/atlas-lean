# Acceptance above one half bounds the noisy cubic Walsh sum from below

For a function
with values $+1$ or $-1$ on a finite sign cube, choose two independent uniform points and flip
each coordinate of their product independently with probability $p\in[0,1]$. If their output
product agrees with the third output with probability at least $1/2+e$ for a real $e$, then
$\sum_S \widehat f(S)^3(1-2p)^{|S|}\ge2e$, where the coefficients use uniform averaging.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §19.3.3, Lemma 19.12, p. 392, <https://theory.cs.princeton.edu/complexity/book.pdf>, for small positive noise and acceptance exactly $1/2+e$; the bound for every $p\in[0,1]$ and acceptance at least $1/2+e$ is proved here.
