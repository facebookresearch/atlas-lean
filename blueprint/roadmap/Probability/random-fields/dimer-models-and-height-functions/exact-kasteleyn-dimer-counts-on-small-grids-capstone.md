# Exact Kasteleyn dimer counts on the $2 \times 2$ and $2 \times 4$ grids and failure of a non-Kasteleyn weighting

Evaluating the complex Kasteleyn matrix with horizontal weights $1$ and vertical weights $i$ gives $\det K_{2\times 2} = 4$ ($2$ tilings) and $\det K_{2\times 4} = 25$ ($F_5 = 5$ tilings), whereas replacing the vertical weights by $+1$ breaks the face phase condition and gives $\det = 0$ on the $2 \times 2$ grid.

For positive integers $m, n$ with $mn$ even, order the vertices of the $m \times n$ grid $P_m \square P_n$ row by row and form the $mn \times mn$ skew-symmetric Kasteleyn matrix $K_{m,n} = I_m \otimes A_n + i\, A_m \otimes I_n$, where $A_r$ is the $r \times r$ skew-symmetric path matrix with $(A_r)_{s, s+1} = 1$ and $(A_r)_{s+1, s} = -1$ (so horizontal edges oriented rightward carry weight $1$ and vertical edges oriented downward carry weight $i$, satisfying the bipartite Kasteleyn face condition $\frac{1 \cdot 1}{i \cdot i} = -1$ on every $4$-cycle).

1. **Exact $2 \times 2$ grid:** With vertex order $(0,0), (0,1), (1,0), (1,1)$, the Kasteleyn matrix is

$$
K_{2,2} = \begin{pmatrix} 0 & 1 & i & 0 \\ -1 & 0 & 0 & i \\ -i & 0 & 0 & 1 \\ 0 & -i & -1 & 0 \end{pmatrix}.
$$

Its Pfaffian is $\operatorname{Pf}(K_{2,2}) = (1)(1) - (i)(i) + 0 = 2$ and its determinant is $\det(K_{2,2}) = \operatorname{Pf}(K_{2,2})^2 = 4$ (matching its spectrum $\{\pm 1 \pm i\}$, whose product is $(1+i)(1-i)(-1+i)(-1-i) = 4$), so the number of domino tilings is $Z_{2,2} = \sqrt{|\det(K_{2,2})|} = 2$.

2. **Exact $2 \times 4$ grid:** The eigenvalues of $A_r$ are $2i\cos(\pi j/(r+1))$ ($1 \le j \le r$), so the eigenvalues of $K_{2,4} = I_2 \otimes A_4 + i\,A_2 \otimes I_4$ are $-2\cos(\pi j/3) + 2i\cos(\pi k/5)$ for $j \in \{1, 2\}$ and $k \in \{1, 2, 3, 4\}$. Writing $\varphi = (1 + \sqrt{5})/2$ so that $\{2\cos(\pi k/5)\}_{k=1}^4 = \{\varphi, \varphi^{-1}, -\varphi^{-1}, -\varphi\}$ and $\{2\cos(\pi j/3)\}_{j=1}^2 = \{1, -1\}$, we obtain

$$
\det(K_{2,4}) = \prod_{k=1}^4 \left(-\Bigl(1 + 4\cos^2\frac{\pi k}{5}\Bigr)\right) = (1 + \varphi^2)^2(1 + \varphi^{-2})^2 = \bigl(2 + \varphi^2 + \varphi^{-2}\bigr)^2 = 5^2 = 25,
$$

hence $Z_{2,4} = \sqrt{|\det(K_{2,4})|} = 5 = F_5$ (the fifth Fibonacci number, matching the recurrence $Z_{2,n} = Z_{2,n-1} + Z_{2,n-2}$ with $Z_{2,1} = 1$, $Z_{2,2} = 2$).

3. **Failure of a non-Kasteleyn weighting:** Replacing the vertical weight $i$ by $+1$ on the $2 \times 2$ grid yields the skew-symmetric matrix $M_{2,2} = I_2 \otimes A_2 + A_2 \otimes I_2$, for which the bipartite alternating face phase ratio is $\frac{1 \cdot 1}{1 \cdot 1} = +1 \ne -1$ (violating the Kasteleyn face condition). Its rows $2$ and $3$ coincide, so $\operatorname{Pf}(M_{2,2}) = 1 - 1 = 0$ and $\det(M_{2,2}) = 0$ (and likewise the unweighted symmetric adjacency matrix has $\det = 0$), failing to count the $2$ valid tilings because the two matchings cancel with opposite signs. On the $2 \times 4$ grid, the same non-Kasteleyn weight $+1$ gives $\det(M_{2,4}) = (1 - \varphi^2)^2(1 - \varphi^{-2})^2 = 1$, returning $\sqrt{1} = 1 \ne 5$.

## Depends on

- [Kasteleyn's Pfaffian and determinant theorem for planar dimer models](kasteleyn-pfaffian-and-determinant-theorem.md)
- [Kasteleyn–Temperley–Fisher formula for domino tilings of rectangular grids](kasteleyn-temperley-fisher-grid-dimer-formula.md)

## Proof depends on

- [Kasteleyn's Pfaffian and determinant theorem for planar dimer models](kasteleyn-pfaffian-and-determinant-theorem.md)
- [Kasteleyn–Temperley–Fisher formula for domino tilings of rectangular grids](kasteleyn-temperley-fisher-grid-dimer-formula.md)

## Sources

- P. W. Kasteleyn, *The statistics of dimers on a lattice: I. The number of dimer arrangements on a quadratic lattice*, Physica 27 (1961), 1209–1225, [ScienceDirect](https://doi.org/10.1016/0031-8914(61)90063-5), Section 3.
- R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*, IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230, [AMS](https://doi.org/10.1090/pcms/016/04), Section 3.
