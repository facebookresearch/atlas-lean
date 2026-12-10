# Normalized growth of supercritical multitype Galton–Watson processes

Let $K\ge1$ types be given and let $(Z_n)_{n\ge0}$ be a [multitype Galton–Watson process](multitype-galton-watson-processes.md) with row vectors $Z_n\in\mathbb N^K$, so that $\mathbb E[Z_{n+1}\mid Z_0,\ldots,Z_n]=Z_nM$ for the mean matrix $M=(M_{ij})$. Assume:

- every offspring law has finite second moments;
- $M$ is primitive, with Perron root $\rho>1$, and by the [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md) let $u>0$ and $v>0$ satisfy $Mu=\rho u$, $v^{\mathsf T}M=\rho v^{\mathsf T}$ and $v\cdot u=1$;
- the process is nonsingular, that is, it is not the case that every individual has exactly one child almost surely;
- the initial population is deterministic, $Z_0=z_0\in\mathbb N^K\setminus\{0\}$, or more generally $Z_0$ is independent of the offspring variables with $\mathbb E\|Z_0\|^2<\infty$.

Then

$$W_n=\frac{Z_n\cdot u}{\rho^n}$$

is a nonnegative martingale for the natural filtration that converges almost surely and in $L^2$ to a limit $W$, and

$$\frac{Z_n}{\rho^n}\longrightarrow W\,v\qquad\text{almost surely}.$$

For $K=1$ this is the [Galton–Watson martingale and its finite-variance limit](galton-watson-martingale-w-n-z-n-m-n.md) with $u=v=1$ and $\rho=m$.

## Depends on

- [Mean identity for multitype Galton–Watson processes](multitype-galton-watson-processes.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Proof depends on

- [The Galton–Watson martingale and its finite-variance limit](galton-watson-martingale-w-n-z-n-m-n.md)

## Expansion

**Perron scalar and offspring fluctuations.** Let $\mathcal F_n$ record the generation history through $Z_n$, before reproduction by generation $n$. Set $\Delta Z_j=Z_j-Z_{j-1}M$ for $j\ge1$. Its conditional mean given $\mathcal F_{j-1}$ is zero. Since $u$ has strictly positive coordinates and $Mu=\rho u$, the mean recursion gives $\mathbb E\lVert Z_n\rVert_1\le \rho^n\mathbb E(Z_0u)/\min_i u_i$. To bound $\mathbb E[\lVert\Delta Z_j\rVert_2^2\mid\mathcal F_{j-1}]$, sum the squared Euclidean deviations of the centered offspring vectors: conditional independence across parents kills the cross terms, and the finitely many types give a finite maximum of the single-parent second moments of these deviations. There is no need for independence of the coordinates of one offspring vector. Taking expectations yields $\mathbb E\lVert\Delta Z_j\rVert_2^2=O(\rho^{j-1})$.

The conditional mean identity makes $W_n$ a martingale. Its increments $\rho^{-j}\Delta Z_j u$ are orthogonal in $L^2$ across generations and to the square-integrable $W_0$. The fluctuation bound and $\rho>1$ make their second moments summable, so the martingale is bounded in $L^2$. Apply the [$L^p$ martingale convergence theorem](../../martingales/martingale-convergence-theorems/tendsto-e-lp-norm-limit-process-of-e-lp.md) at $p=2$, as in the single-type proof, to obtain almost-sure and $L^2$ convergence of $W_n$.

**Complementary component.** Put $A=M/\rho$, $P=uv^{\mathsf T}$, $Q=I-P$, and $R=A-P$. The normalization gives $P^2=P$ and $AP=PA=P$, so $Q$ commutes with $A$ and projects onto the complementary invariant subspace. The strict spectral gap makes the restriction of $A$ to that subspace have spectral radius less than one (the component vanishes if the subspace is zero). To turn this into a power estimate, use the finite-dimensional spectral power bound, allowing for nontrivial Jordan blocks: for any $r$ strictly between that spectral radius and $1$, obtain $\lVert A^kQ\rVert_{\mathrm{op}}\le C r^k$. For $k\ge1$, $A^kQ=R^k$; at $k=0$ the factor is $Q$, not $R^0$.

Iterating the one-generation recursion gives

$$
\rho^{-n}Z_nQ=Z_0 A^nQ+\sum_{j=1}^{n}\rho^{-j}\Delta Z_j A^{n-j}Q.
$$

For fixed $n$, the summands are orthogonal in $L^2$ after their deterministic linear maps, and each is orthogonal to the first term, which is measurable at generation zero. Use this and the fluctuation and power bounds to obtain

$$
\mathbb E\lVert\rho^{-n}Z_nQ\rVert_2^2
\le C'\left(\mathbb E\lVert Z_0\rVert_2^2 r^{2n}+\sum_{j=1}^n\rho^{-j}r^{2(n-j)}\right).
$$

The right-hand side is summable in $n$ by the two geometric series. Chebyshev’s inequality and Borel–Cantelli give almost-sure convergence of the complementary component to zero. For the Perron component, $\rho^{-n}Z_nP=W_n v^{\mathsf T}$ in row notation, with coordinates $W_n v$ as in the statement.

- The reduction to one type.
- A guard showing that the hypothesis on $Z_0$ is needed for $L^2$ convergence: with one type, deterministic offspring number $2$ and a random $Z_0$ with $\mathbb EZ_0^2=\infty$, one has $W_n=Z_0$ for all $n$, which converges but is not in $L^2$.

## Sources

- T. E. Harris, [*Some Mathematical Models for Branching Processes*](https://digicoll.lib.berkeley.edu/nanna/record/112763/files/math_s2_article-22.pdf?withWatermark=0&withMetadata=0&registerDownload=1&version=1), *Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability* (1951), pp. 305–328, §3, printed pp. 312–315. For the positively regular case with fixed initial population and finite second moments, see equation (3.5) for the spectral remainder after the rank-one term, (3.6)–(3.8) for the Perron scalar martingale, and (3.10)–(3.17), especially (3.12), for the vector second-moment argument. The separate projection and martingale-difference estimates above are a proof roadmap for the stated hypotheses, not Harris's formulation of a random-start theorem.
- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Chapter V (background).
