# Foldable linear codes

Let $c,k_0\ge 1$ and $\mathbb{F}$ a field. A family of linear codes $C_0\subseteq\mathbb{F}^{n_0}$, $C_1,\dots,C_d$ with generator matrices $G_i\in\mathbb{F}^{k_i\times n_i}$, $k_i=2^{i}k_0$, $n_i=c\,k_i$, is *foldable* if $G_0$ has full row rank $k_0$ and there are diagonal matrices $T_{i},T'_{i}\in\mathbb{F}^{n_{i}\times n_{i}}$ with $T_i-T'_i$ invertible such that

$$
G_{i+1}=\begin{pmatrix}G_i & G_i\\ G_iT_i & G_iT'_i\end{pmatrix}.
$$

## Remarks

These consequences of the definition are derived in the Expansion.

Thus a message $(m_0,m_1)$ of length $k_{i+1}$ encodes to $(m_0G_i+m_1G_iT_i,\;m_0G_i+m_1G_iT'_i)$, and from any two coordinates $j$, $j+n_i$ of a codeword of $C_{i+1}$ one recovers the $j$-th coordinates of $m_0G_i$ and $m_1G_i$.

## Expansion

Write a message of length $k_{i+1}$ as $(m_0,m_1)$ with $m_0,m_1\in\mathbb{F}^{k_i}$. Multiplying it by the block
matrix gives $(m_0,m_1)G_{i+1}=(m_0G_i+m_1G_iT_i,\;m_0G_i+m_1G_iT'_i)$. Write $u=m_0G_i$ and $v=m_1G_i$, and $t_j$,
$t'_j$ for the $j$-th diagonal entries of $T_i$, $T'_i$. As these matrices are diagonal, the coordinates $j$ and
$j+n_i$ of the codeword are $a=u_j+v_jt_j$ and $b=u_j+v_jt'_j$. The diagonal matrix $T_i-T'_i$ is invertible, so
$t_j\ne t'_j$, and then $v_j=(a-b)/(t_j-t'_j)$ and $u_j=a-v_jt_j$.

## Sources

- Hadas Zeilberger, Binyi Chen, Ben Fisch, "BaseFold: Efficient Field-Agnostic Polynomial Commitment Schemes from Foldable Codes", CRYPTO (2024), IACR ePrint 2023/1705.
- The full-rank condition on $G_0$ is the `base_rank` field of `Cslib.CodingTheory.FoldableLinearCode`.
