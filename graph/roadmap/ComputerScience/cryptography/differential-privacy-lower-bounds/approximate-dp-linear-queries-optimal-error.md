# Geometry of differential privacy: the sparse and approximate cases

Nikolov, Talwar and Zhang gave efficient approximately differentially private mechanisms for linear queries whose worst-case mean squared error is within polylogarithmic factors of an efficiently computable lower bound on the optimal error, for unrestricted and for sparse databases.

**Theorem (Nikolov–Talwar–Zhang, 2013).** Let $d, N \ge 2$ and let $A \in \mathbb{R}^{d \times N}$ define $d$ linear queries $x \mapsto A x$ on histograms $x \in \mathbb{R}^N$, with two histograms neighbouring when $\lVert x - x' \rVert_1 \le 1$. For a mechanism $M$ and a set $X \subseteq \mathbb{R}^N$ define the worst-case expected squared error $\mathrm{err}_M(A, X) = \sup_{x \in X} \mathbb{E}\,\lVert M(x) - A x \rVert_2^2$, and write $\mathrm{err}_M(A) = \mathrm{err}_M(A, \mathbb{R}^N)$ and $\mathrm{err}_M(A, n) = \mathrm{err}_M(A, n B_1^N)$, where $B_1^N$ is the unit $\ell_1$ ball. There is an absolute constant $\varepsilon_0 > 0$ such that for every $0 < \varepsilon \le \varepsilon_0$ there is $\delta_0(\varepsilon) \in (0, 1)$ such that the following holds for every $0 < \delta \le \delta_0(\varepsilon)$ (the dependence of $\delta_0$ on $\varepsilon$ comes from the group-privacy argument of the source's Lemma 3). (a) Dense case: there are a mechanism $M$, running in time polynomial in $d$ and $N$, that is $(\varepsilon, \delta)$-differentially private, and a number $L_A$ computable in polynomial time, such that $\mathrm{err}_M(A) \le O(\log^2 d \cdot \log(1/\delta)) \cdot L_A$, while every $(\varepsilon, \delta)$-differentially private mechanism $M'$ satisfies $\mathrm{err}_{M'}(A, d/\varepsilon) \ge L_A$, the comparison being over histograms of $\ell_1$ norm at most $d/\varepsilon$. (b) Sparse case: for every integer $1 \le n < d$ there are a polynomial-time $(\varepsilon, \delta)$-differentially private mechanism $M$ and a polynomial-time computable number $L_{A,n}$ such that

$$
\mathrm{err}_M(A, n) \le O\Big(\log^{3/2} d \cdot \sqrt{\log N \cdot \log(1/\delta)} + \log^2 d \cdot \log(1/\delta)\Big) \cdot L_{A,n},
$$

while every $(\varepsilon, \delta)$-differentially private mechanism $M'$ satisfies $\mathrm{err}_{M'}(A, n) \ge L_{A,n}$; this lower bound holds already when the supremum is restricted to integer histograms in $n B_1^N$. For $n \ge d$ the dense mechanism of (a) applies, with the guarantee of (a). The lower bound in (a) is stated over real histograms of $\ell_1$ norm at most $d/\varepsilon$; comparing instead against radius $d$ with $\varepsilon$ explicit is not uniform in $\varepsilon$ (rescaling a radius-$d$ mechanism applied to $\varepsilon x$ by $1/\varepsilon$ preserves privacy but multiplies the squared error by $\varepsilon^{-2}$). In both cases the upper bound holds for every $x$ in the stated domain. (For $d = 1$ the statement is excluded: the displayed factors would vanish, while releasing $Ax$ exactly is not $(\varepsilon, \delta)$-differentially private for any $\delta < 1$.)

## Expansion

For (a) the mechanism computes the minimum-volume enclosing ellipsoid of the symmetric convex hull of the columns of $A$, adds Gaussian noise shaped by that ellipsoid along the subspace spanned by its large axes, and recurses on the orthogonal complement; the lower bound $L_A$ collects, over the levels of the recursion, the spectral (determinant-type) lower bounds for approximate differential privacy that follow from a reconstruction argument on $d$-sparse inputs. For (b) the noisy answer is additionally projected, in a least-squares sense, onto the scaled body $n K$ where $K$ is the symmetric convex hull of the columns, which reduces the error when $n$ is small; the matching lower bound restricts the reconstruction argument to databases of size $n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Worst-case expected squared error over a domain of histograms, with the dense ($\mathbb{R}^N$) and sparse ($n B_1^N$) domains.
- Minimum-volume enclosing ellipsoids (John's theorem) and the recursive ellipsoid decomposition.
- Spectral lower bounds for approximate differential privacy obtained from reconstruction attacks, including the restriction to small databases.

## Depends on

- [The matrix mechanism is differentially private](../matrix-mechanisms/matrix-mechanism-privacy.md)

## Proof depends on

- [The matrix mechanism is differentially private](../matrix-mechanisms/matrix-mechanism-privacy.md)
- [Packing lower bound for pure differential privacy](../differential-privacy/packing-lower-bound-for-pure-differential.md)

## Sources

- A. Nikolov, K. Talwar and L. Zhang, "The geometry of differential privacy", Proc. 45th ACM STOC (2013), 351–360, [https://doi.org/10.1145/2488608.2488652](https://doi.org/10.1145/2488608.2488652) (numbered as in the full version, arXiv:1212.0297: Theorem 13 with Lemma 7 (dense case, comparison radius $d/\varepsilon$), Lemma 3 (group-privacy lower bound, which forces $\delta$ to depend on $\varepsilon$) and the remark after it (integer histograms), and Theorem 14 (sparse case, for sufficiently small $\varepsilon$ and $\delta$ relative to $\varepsilon$); §1.1 defines the error measure).
