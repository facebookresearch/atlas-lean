# Orders of vanishing and principal divisors

Let $C$ be a smooth projective geometrically integral curve over a perfect field $k$, and let $k(C)$ be its function field. At a closed point $R$ of $C$, the local ring $\mathcal O_{C,R}$ is a discrete valuation ring. A uniformizer is a generator $t_R$ of its maximal ideal. For $f\in k(C)^\times$, the order of vanishing $v_R(f)$ is the unique integer $a$ for which $t_R^{-a}f$ is a unit of $\mathcal O_{C,R}$. The order is independent of the uniformizer: a positive order is a zero, and a negative order is a pole.

The **principal divisor** of $f$ is

$$
\operatorname{div}(f)=\sum_R v_R(f)(R),
$$

where the sum is over closed points and $(R)$ denotes the formal generator associated to $R$. The sum is finite because $f$ and its inverse are both regular on a common nonempty open subset of the curve, whose complement is a finite set of closed points. Orders add under multiplication, so $\operatorname{div}(fg)=\operatorname{div}(f)+\operatorname{div}(g)$ for $f,g\in k(C)^\times$.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23, “Divisors and the Weil pairing,” MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, p. 2 (Definition 23.3, the discrete valuation ring discussion, and Remark 23.5), p. 4 (Corollary 23.10), and pp. 5–6 (Definition 23.13 and Remark 23.14).
- S. D. Galbraith, Mathematics of Public Key Cryptography, Cambridge University Press (2012), doi:10.1017/CBO9781139012843; author’s version 2.0 (October 31, 2018), Definition 7.7.2, p. 136, for the divisor of a function, and Theorem 7.7.1, plane-curve case, for the finiteness of its zeros and poles.
