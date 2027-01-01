# Addition formula for Miller functions

The Miller function for a sum of two indices is the product of the corresponding Miller functions and one line factor. This is the identity used in [Miller's algorithm](millers-algorithm.md).

**Theorem.** Let $E$ be an elliptic curve over a perfect field $k$, let $O$ be its identity, and fix a uniformizer $t$ at $O$. For each $R\in E(k)$ and $j\in\mathbb Z$, let $f_{j,R}$ be the Miller function normalized with respect to $t$. For $A,B\in E(k)$, let $G_{A,B}$ be the line function normalized with respect to the same $t$, with divisor $(A)+(B)-(A+B)-(O)$. Write $[j]R$ for integer scalar multiplication on $E(k)$ and $(R)$ for the point divisor. Then for every $P\in E(k)$ and all $m,n\in\mathbb Z$,

$$
f_{m+n,P}=f_{m,P}f_{n,P}G_{[m]P,[n]P},
\qquad
f_{mn,P}=f_{m,P}^{\,n}f_{n,[m]P}=f_{n,P}^{\,m}f_{m,[n]P}.
$$

These are identities in $k(E)^\times$, so negative exponents mean inverses in the function field. No torsion hypothesis on $P$ or restriction on the indices is required.

## Depends on

- [Miller functions](miller-functions.md)
- [Normalization at a rational point](normalization-at-a-rational-point.md)

## Proof depends on

- [Orders of vanishing and principal divisors](orders-of-vanishing-and-principal-divisors.md)
- [Rational functions with zero divisor are constant](rational-function-divisor-kernel.md)

## Expansion

Write $D_j(R)=j(R)-(j-1)(O)-([j]R)$ for the divisor of $f_{j,R}$. The leading coefficient at $O$ for the fixed uniformizer is multiplicative: orders add under multiplication, and the resulting local units are evaluated by a ring homomorphism. Thus products and inverses of normalized functions are normalized. Two normalized functions with the same divisor have constant quotient, and that quotient has leading coefficient $1$, so it is the constant $1$.

Put $A=[m]P$ and $B=[n]P$. For the addition formula,

$$
\begin{aligned}
\operatorname{div}(f_{m,P}f_{n,P}G_{A,B})
&=D_m(P)+D_n(P)+(A)+(B)-(A+B)-(O)\\
&=(m+n)(P)-(m+n-1)(O)-([m+n]P)\\
&=D_{m+n}(P).
\end{aligned}
$$

For the multiplication formula,

$$
\begin{aligned}
\operatorname{div}(f_{m,P}^{\,n}f_{n,A})
&=nD_m(P)+D_n(A)\\
&=mn(P)-(mn-1)(O)-([mn]P)\\
&=D_{mn}(P).
\end{aligned}
$$

Equality follows by normalization, and interchanging $m$ and $n$ gives the other expression for $f_{mn,P}$. The divisor computations also apply when points coincide. If $A=O$ or $B=O$, then $G_{A,B}=1$ because it is normalized with zero divisor. Likewise $f_{0,R}=f_{1,R}=1$ for every $R\in E(k)$.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23, “Divisors and the Weil pairing,” MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, pp. 6–8 (Definition 23.16, the line-function divisor, and normalization), and pp. 10–11 (Definition 23.23 and Lemma 23.24(i)–(iii), including the proof).

Bibliographic cross-reference; the statement and proof above use Sutherland's notes.

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Exercise 26.3.5.
