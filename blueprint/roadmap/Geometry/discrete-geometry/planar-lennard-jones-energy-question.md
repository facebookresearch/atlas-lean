# Unrestricted planar Lennard–Jones crystallization: the bulk energy question

Fix $r_0>0$ and set

$$
V(r)=\frac1{12}\left(\frac{r_0}{r}\right)^{12}-\frac1{6}\left(\frac{r_0}{r}\right)^6,\qquad r>0.
$$

At zero temperature, let $E(N)$ be the infimum of $\sum_{1\le i<j\le N}V(|x_i-x_j|)$ over pairwise distinct $x_1,\ldots,x_N\in\mathbb R^2$. There is no confining box and no prescribed density. Write $e_\infty=\lim_{N\to\infty}E(N)/N$ for the bulk energy per particle; stability and subadditivity give a finite limit for this potential.

For a planar Bravais lattice $\Gamma=B\mathbb Z^2$, with $B$ an invertible real $2\times2$ matrix, let

$$
\mathcal E(\Gamma)=\frac12\sum_{g\in\Gamma\setminus\{0\}} V(|g|).
$$

The factor $1/2$ matches the unordered pairs in $E(N)$. Let $\mathcal T$ be the triangular lattice spanned over $\mathbb Z$ by $(1,0)$ and $(1/2,\sqrt3/2)$.

**Question.** Is the bulk minimum over all planar configurations equal to the best triangular-lattice energy over all scales; that is, does

$$
e_\infty=\inf_{s>0}\mathcal E(s\mathcal T)
$$

hold?

This question asks for equality of two energies, not a description of finite minimizers, defects, or local limits. The [fixed-density Bravais comparison](planar-lennard-jones-fixed-density-bravais.md) concerns a restricted class at a prescribed covolume; it does not supply the unrestricted comparison. Figure 1 of the source illustrates the question numerically, not as a proof.

## Sources

- Xavier Blanc and Mathieu Lewin, [*The crystallization conjecture: a review*](https://arxiv.org/abs/1504.01153v2), arXiv:1504.01153v2 (2015), §1.1, equations (2)–(3) and Figure 1 (pp. 3–4); §1.3, equations (8)–(10) (pp. 5–6); §2.3 (pp. 10–11) for the crystallization setting; and §2.5, equation (23) (p. 13) for the lattice energy and the distinction between fixed and free density.
