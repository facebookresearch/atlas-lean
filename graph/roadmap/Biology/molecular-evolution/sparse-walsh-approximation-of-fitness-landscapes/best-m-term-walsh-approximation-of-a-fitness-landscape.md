# Best m-term Walsh approximation of a fitness landscape

**Setting.** Consider $L$ biallelic loci, the genotypes $g \in \{0,1\}^L$ and a fitness landscape $W : \{0,1\}^L \to \mathbb{R}$. Identify $h \in \{0,1\}^L$ with its support $S_h = \{i : h_i = 1\}$. The *epistatic (Walsh) coefficient* of $W$ at $h$, which measures the interaction among the loci in $S_h$ (order $|S_h|$), is the [Walsh–Fourier coefficient](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

$$E_W(h) = \hat W(S_h) = 2^{-L} \sum_{g \in \{0,1\}^L} (-1)^{g \cdot h}\, W(g),$$

so that $W(g) = \sum_h (-1)^{g \cdot h} E_W(h)$; in vector form $\vec E_W = 2^{-L}\Psi \vec W$ with the Sylvester–Hadamard matrix $\Psi_{g,h} = (-1)^{g \cdot h}$. A *subsetting approximation* with $m$ terms ($0 \le m \le 2^L$) keeps a set $K$ of $m$ indices $h$ and discards the others:

$$W^{(K)}(g) = \sum_{h \in K} (-1)^{g \cdot h} E_W(h).$$

**Theorem.** Among all subsetting approximations with $m$ terms, the sum of squares $\sum_g \big(W(g) - W^{(K)}(g)\big)^2$ is minimized exactly by the sets $K$ consisting of $m$ indices whose coefficients $E_W(h)$ are largest in absolute value. The minimum equals $2^L$ times the sum of squares of the discarded coefficients.

In particular, truncating a landscape to all interactions of order at most $k$ is least-squares optimal among subsetting approximations with as many terms only if the coefficients it keeps are the largest in absolute value.

## Remarks

**The source's version.** Weinreich, Lan, Jaffe and Heckendorn, Section 2.3: since the Fourier–Walsh transformation is orthogonal, for a given $m$ the subsetting approximation $\overrightarrow{W^{(m)}}={\boldsymbol\Psi}\overrightarrow{E_W^{(m)}}$ lies at the smallest sum-of-squares distance from the fitness function $\overrightarrow{W}$ exactly when $\overrightarrow{E_W^{(m)}}$ keeps the $m$ components of $\overrightarrow{E_W}$ that are largest in absolute value (see Appendix); and subsetting approximations based on interaction order, rather than on the absolute size of the epistatic terms, have recently been used elsewhere [55]. The page writes a subsetting approximation through the set $K$ of the indices it keeps.

**The source's claims beyond the statement above.** In its Introduction, "Epistasis and Fitness Landscape Topography": several peaks, for instance, can only exist when some mutations are beneficial only conditionally, which is known as sign epistasis [49, 68]. In its Discussion, "Epistasis and the Efficiency of Natural Selection": how sign epistasis relates to epistatic order is only now being worked out [13].

## Depends on

- [Fourier–Walsh coefficient under the uniform measure](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

## Proof depends on

- [Parseval's identity on the Boolean cube](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-parseval.md)

## Sources

- D. M. Weinreich, Y. Lan, J. Jaffe and R. B. Heckendorn, "The Influence of Higher-Order Epistasis on Biological Fitness Landscape Topography", *Journal of Statistical Physics* 172(1) (2018), 208–225, Sect. 2.2 (Eq. 1), Sect. 2.3 (subsetting approximations), the Appendix (Theorems 1 and 2), the Introduction and the Discussion. <https://doi.org/10.1007/s10955-018-1975-3> (PMC5986866)
