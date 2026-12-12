# Floyd detects a Pollard-rho discrete-logarithm collision

Let $x_1,x_2,\ldots$ be a Pollard-rho walk. Suppose its tail has length $\ell_t$ and its cycle has length $\ell_h>0$, so that its first repeated value is

$$
x_{\ell_t+\ell_h}=x_{\ell_t}.
$$

Then $x_{2i}=x_i$ exactly when $i\ge\ell_t$ and $\ell_h$ divides $i$. In particular, some index $i$ with

$$
\ell_t\le i<\ell_t+\ell_h
$$

satisfies $x_{2i}=x_i$. Floyd's method therefore detects a collision by advancing one copy of the coefficient-tracked walk once and another copy twice at every comparison. It stores two group elements and their coefficients; every comparison iteration uses three walk updates, hence three group operations.

## Depends on

- [Pollard rho walks for discrete logarithms](pollard-rho-discrete-logarithm-walk.md)

## Proof depends on

None.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 Chapter 14, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, read December 12, 2026, Section 14.2.2, Lemma 14.2.3 and Algorithm 16, printed pp. 289–290, with the three-group-operation count in the proof following Heuristic 14.2.10, printed p. 292.
