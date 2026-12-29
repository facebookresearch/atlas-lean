# The fundamental circuit basis

Let $M$ be a matroid with finite ground set $E$ and let $B$ be any base of $M$.
Let $(v_e)_{e\in E}$ represent $M$ in a vector space over the two-element field
$\mathbb F_2$: independence in $M$ agrees with linear independence of the corresponding
indexed vectors. Write $C$ for the cycle space, the kernel of the column map
$x\mapsto\sum_{e\in E}x_e v_e$ on $\mathbb F_2^E$.

Restriction is a linear isomorphism

$$
C\longrightarrow\mathbb F_2^{E\setminus B},\qquad x\longmapsto x|_{E\setminus B}.
$$

For each $j\in E\setminus B$, the corresponding basis vector of $C$ is the
indicator of the fundamental circuit of $j$ with respect to $B$, the unique circuit
in $B\cup\{j\}$. Its entry at $e\in E$ is one on that circuit and zero elsewhere.

The dimension of $C$ is $|E|-|B|$. This includes $B=E$, with the empty basis.

## Sources

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on binary matroids (not read; unverified).
