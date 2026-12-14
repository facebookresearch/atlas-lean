# Best m-term Walsh approximation of a fitness landscape

**Setting.** Consider $L$ biallelic loci, the genotypes $g \in \{0,1\}^L$ and a fitness landscape $W : \{0,1\}^L \to \mathbb{R}$. Identify $h \in \{0,1\}^L$ with its support $S_h = \{i : h_i = 1\}$. The *epistatic (Walsh) coefficient* of $W$ at $h$, which measures the interaction among the loci in $S_h$ (order $|S_h|$), is the [Walsh–Fourier coefficient](../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

$$E_W(h) = \hat W(S_h) = 2^{-L} \sum_{g \in \{0,1\}^L} (-1)^{g \cdot h}\, W(g),$$

where $g \cdot h$ is the number of loci $i$ with $g_i = h_i = 1$; in vector form $\vec E_W = 2^{-L}\Psi \vec W$ with the Sylvester–Hadamard matrix $\Psi_{g,h} = (-1)^{g \cdot h}$. The *[subsetting approximation](subsetting-approx.md)* that keeps a set $K$ of indices $h$ and discards the others is

$$W^{(K)}(g) = \sum_{h \in K} (-1)^{g \cdot h} E_W(h).$$

**Theorem.** Let $m \in \mathbb{N}$, and write $\mathrm{err}(K) = \sum_g \big(W(g) - W^{(K)}(g)\big)^2$ for the sum of squares of $W^{(K)}$. Then:

1. $\mathrm{err}(K) = 2^L \sum_{h \notin K} E_W(h)^2$ for every set $K$ of indices: $2^L$ times the sum of squares of the discarded coefficients;
2. a set $K$ of $m$ indices satisfies $\mathrm{err}(K) \le \mathrm{err}(K')$ for every set $K'$ of $m$ indices if and only if $|E_W(h')| \le |E_W(h)|$ for all $h \in K$ and $h' \notin K$, that is, exactly when $K$ consists of $m$ indices whose coefficients are largest in absolute value;
3. if $m \le 2^L$, there is a set $K$ of $m$ indices with $|E_W(h')| \le |E_W(h)|$ for all $h \in K$ and $h' \notin K$;
4. for every $k \in \mathbb{N}$, the truncation to all interactions of order at most $k$, the set $K_k$ of the indices $h$ with $|S_h| \le k$, satisfies $\mathrm{err}(K_k) \le \mathrm{err}(K')$ for every set $K'$ with as many indices as $K_k$ if and only if $|E_W(h')| \le |E_W(h)|$ for all $h \in K_k$ and $h' \notin K_k$.

## Remarks

The landscape is recovered from its coefficients, $W(g) = \sum_h (-1)^{g \cdot h} E_W(h)$ ([Fourier inversion on the Boolean cube](../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-expansion.md)).

**The source's version.** Weinreich, Lan, Jaffe and Heckendorn, Section 2.3: "As a consequence of the orthogonality of the Fourier–Walsh transformation, the sum of squares distance between fitness function $\overrightarrow{W}$ and subsetting approximation $\overrightarrow{W^{(m)}}={\boldsymbol\Psi}\overrightarrow{E_W^{(m)}}$ is minimized for given $m$ if and only if $\overrightarrow{E_W^{(m)}}$ uses the $m$ largest components in absolute value of $\overrightarrow{E_W}$ (see Appendix)." and "(Subsetting approximations defined by interaction order rather than absolute magnitude of epistatic terms were recently employed elsewhere [55].)" The page writes a subsetting approximation through the set $K$ of the indices it keeps.

**The source's claims beyond the statement above.** In its Introduction, "Epistasis and Fitness Landscape Topography": "For example, multiple peaks require the presence of mutations that are only conditionally beneficial (called sign epistasis [49, 68])." In its Discussion, "Epistasis and the Efficiency of Natural Selection": "But connections between sign epistasis and epistatic order are only now being developed [13]."

## Sources

- D. M. Weinreich, Y. Lan, J. Jaffe and R. B. Heckendorn, "The Influence of Higher-Order Epistasis on Biological Fitness Landscape Topography", *Journal of Statistical Physics* 172(1) (2018), 208–225, Sect. 2.2 (Eq. 1), Sect. 2.3 (subsetting approximations), the Appendix (Theorems 1 and 2), the Introduction and the Discussion. <https://doi.org/10.1007/s10955-018-1975-3> (PMC5986866)
