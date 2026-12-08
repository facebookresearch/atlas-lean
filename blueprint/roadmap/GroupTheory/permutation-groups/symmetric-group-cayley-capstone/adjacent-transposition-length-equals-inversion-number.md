# Word length in adjacent transpositions equals inversion number

For every $n \ge 2$ and every permutation $\pi \in S_n$, the word length $\ell_{S_{\mathrm{adj}}}(\pi)$ in the adjacent-transposition generating set $S_{\mathrm{adj}} = \{(1\,2), \dots, (n-1\,n)\}$ equals the inversion number $\mathrm{inv}(\pi)$.

Let $n \ge 2$ and let $S_{\mathrm{adj}} = \{s_1, \dots, s_{n-1}\} \subseteq S_n$ be the symmetric generating set of adjacent transpositions $s_i = (i\ i+1)$ ($1 \le i \le n - 1$). Then for every $\pi \in S_n$, the Coxeter word length $\ell_{S_{\mathrm{adj}}}(\pi) = d_{S_{\mathrm{adj}}}(\mathrm{id}, \pi)$ (the minimum number of factors in an expression of $\pi$ as a product of elements of $S_{\mathrm{adj}}$) equals its inversion number:

$$\ell_{S_{\mathrm{adj}}}(\pi) = \mathrm{inv}(\pi).$$

Right multiplication by $s_i = (i\ i+1)$ swaps positions $i$ and $i + 1$ in the one-line notation of $\pi$, changing $\mathrm{inv}(\pi)$ by $+1$ if $\pi(i) < \pi(i+1)$ and by $-1$ if $\pi(i) > \pi(i+1)$. This implies $\mathrm{inv}(\pi) \le \ell_{S_{\mathrm{adj}}}(\pi)$, while every non-identity permutation has a descent $\pi(i) > \pi(i+1)$, so induction on $\mathrm{inv}(\pi)$ holds with equality.

## Depends on

- [Inversion number of a permutation](permutation-inversion-number.md)
- [Word distance of a finite subset of a group](../../geometric-group-theory/hilbert-space-compression/word-dist.md)

## Proof depends on

- [Inversion number of a permutation](permutation-inversion-number.md)
- [Word distance of a finite subset of a group](../../geometric-group-theory/hilbert-space-compression/word-dist.md)

## Sources

- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231, Springer (2005), Proposition 1.5.2, [DOI: 10.1007/3-540-27596-7](https://doi.org/10.1007/3-540-27596-7).
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012), Section 1.3, [DOI: 10.1017/cbo9781139058520](https://doi.org/10.1017/cbo9781139058520).
