# Reduction of three-block words in the presentation quotient

Fix an integer $n\ge 2$. Let $F=\mathbb Z\langle x,y\rangle$ be the ring of finite integer linear combinations of words in two distinct letters $x,y$, with multiplication given by concatenation and the empty word as identity. Let $J$ be the smallest two-sided ideal of $F$ containing $x^n$, $y^n$, and $xy+y^{n-1}x^{n-1}-1$. In the quotient ring $R_n=F/J$, write $\bar x=x+J$ and $\bar y=y+J$. A zeroth power denotes the identity. For all nonnegative integers $k,l,m$ with $m\ge l$, the following identities hold in $R_n$:

$$
\begin{aligned}
\bar x^k\bar y^l\bar x^m &= \begin{cases}
\bar y^{l-k}\bar x^m & \text{if } k\le l,\\
\bar x^{k+m-l} & \text{if } k>l,
\end{cases}\\[4pt]
\bar y^m\bar x^l\bar y^k &= \begin{cases}
\bar y^m\bar x^{l-k} & \text{if } k\le l,\\
\bar y^{k+m-l} & \text{if } k>l.
\end{cases}
\end{aligned}
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Martin Kassabov, "Presentations of matrix rings", Groups, Complexity, Cryptology 2 (2010), 51–57, doi:10.1515/GCC.2010.003; arXiv:0907.3701v1, Lemma 2, pp. 1–2, with the exponent in the first branch as in the proof on p. 2.
