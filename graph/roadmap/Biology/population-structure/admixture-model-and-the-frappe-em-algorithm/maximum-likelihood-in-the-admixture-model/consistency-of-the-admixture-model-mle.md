# Consistency of the admixture model MLE

**Model.** There are $N$ individuals, $M$ bi-allelic markers and $K$ ancestral populations. Individual $i$ has ancestry vector $q_{i,\cdot}\in\mathbb S^K$ (the probability simplex) and population $k$ has allele frequency $p_{k,m}\in[0,1]$ at marker $m$. The genotypes $X_{i,m}\in\{0,1,2\}$ are independent with

$$
X_{i,m}\sim\mathrm{Bin}(2,c_{i,m}),\qquad c_{i,m}=\langle q_{i,\cdot},p_{\cdot,m}\rangle=\sum_{k=1}^Kq_{i,k}p_{k,m}.
$$

The maximum likelihood estimator $(\hat Q^N,\hat P^M)$ maximizes $\sum_{i,m}\log\mathbb{P}_{q,p}(X_{i,m}=x_{i,m})$ over the parameter space $\Theta$.

**Non-identifiability.** For any invertible $K\times K$ matrix $S_K$, $\langle q_{i,\cdot},p_{\cdot,m}\rangle=\langle q_{i,\cdot}S_K,S_K^{-1}p_{\cdot,m}\rangle$, so the likelihood is unchanged whenever $q S_K$ is again a set of ancestries and $S_K^{-1}p$ a set of frequencies; permutation matrices (label switching) are the simplest case. Hence the MLE need not be unique.

**Theorem (consistency for non-unique MLEs).** Let $(q^0,p^0)$ be the true parameters, $c^0_{i,m}$ the true success probabilities, and

$$
d\bigl((q,p),(q^0,p^0)\bigr)=\sum_{i=1}^N\frac{|q_{i,\cdot}-q^0_{i,\cdot}|}{2^i}+\sum_{m=1}^M\frac{|p_{\cdot,m}-p^0_{\cdot,m}|}{2^m},\qquad
\mathcal M(\gamma)=\Bigl\{(q,p)\in\Theta:\lim_{M,N\to\infty}\frac{1}{MN}\sum_{m,i}|c_{i,m}-c^0_{i,m}|<\gamma\Bigr\},
$$

the set of parameters whose success probabilities are, on average, within $\gamma$ of the true ones. Then for all $\epsilon,\gamma>0$,

$$
\lim_{M,N\to\infty}\mathbb{P}\Bigl(\min\bigl\{d\bigl((\hat Q^N,\hat P^M),(q,p)\bigr):(q,p)\in\mathcal M(\gamma)\bigr\}\ge\epsilon\Bigr)=0 .
$$

**Uniqueness criteria.** Call $S_K$ admissible if it is invertible, every row of $\hat qS_K$ lies in $\mathbb S^K$ and every entry of $S_K^{-1}\hat p$ lies in $[0,1]$. For $K=2$, the only admissible $S_2$ are the identity and the swap if and only if (a) there are individuals $i_1,i_2$ with $\hat q_{i_1,1}=1$ and $\hat q_{i_2,1}=0$; (b) there is a marker $m_1$ with $\hat p_{1,m_1}=1>\hat p_{2,m_1}$ or $\hat p_{1,m_1}=0<\hat p_{2,m_1}$; and (c) there is a marker $m_2$ with $\hat p_{2,m_2}=1>\hat p_{1,m_2}$ or $\hat p_{2,m_2}=0<\hat p_{1,m_2}$. (Derivation: by (a) the rows of $S_2$ sum to $1$, so $S_2=\begin{pmatrix}1-a&a\\b&1-b\end{pmatrix}$, and after composing with the swap one may take $1-a-b>0$. Every marker constraint is then an upper bound on $a$ for fixed $b$ and on $b$ for fixed $a$; (b) gives $a\le0$, (c) gives $b\le0$, and (a) gives $a,b\ge0$. Conversely, without (a) one of $(a,b)=(-\varepsilon,0)$, $(0,-\varepsilon)$ is admissible for small $\varepsilon>0$, and without (b) or (c) one of $(\varepsilon,0)$, $(0,\varepsilon)$ is.) The preprint's Corollary 5.2 prints instead: "Let $K = 2$. It holds ($\exists m_1, m_2$: $\hat p_{1,m_1} = 1$, $\hat p_{1,m_2} = 0$, $\hat p_{2,m_1} \ne \hat p_{1,m_1}$, $\hat p_{1,m_2} \ne \hat p_{2,m_2}$, $\exists i_1, i_2$: $\hat q_{i_1,1} = 1$, $\hat q_{i_2,1} = 0$) if and only if ($S_2$ fulfills (2) $\Rightarrow S_2 \in P(E_2)$)." This is false in both directions, and the page differs for that reason. Sufficiency fails: with markers $(\hat p_{1,m},\hat p_{2,m})=(1,\tfrac12),(0,\tfrac12)$ and individuals $\hat q_{\cdot,1}\in\{1,0\}$ the printed hypotheses hold, yet $S_2=\begin{pmatrix}1&0\\b&1-b\end{pmatrix}$ is admissible for every $b\in(0,\tfrac12]$, because both printed anchors constrain only population $1$. Necessity fails: with markers $(1,\tfrac12),(\tfrac12,1)$ and the same individuals only the identity and the swap are admissible, but no marker has $\hat p_{1,m}=0$. The preprint's own proof uses a marker with $\hat p_{2,m_2}=1$, $\hat p_{1,m_2}<1$ (condition (c)), not the printed $\hat p_{1,m_2}=0$. For general $K$, if every population has an individual with $\hat q_{i,\cdot}=e_k$ and, for all $j\ne k$, a marker with $\hat p_{\cdot,m}=e_k+a_{j,m}e_j$, $0<a_{j,m}<1$, with all the $a_{j,m}$ distinct, then only permutations remain. With allele frequencies known and a single individual, the ancestry MLE is consistent provided that, for every $q\ne q^0$, $\lim_{M\to\infty}\frac1M\sum_{m=1}^M D_{\mathrm{KL}}\big(\mathrm{Bin}(2,c^0_{i,m})\,\|\,\mathrm{Bin}(2,c_{i,m})\big)$ exists and is strictly positive (condition (AU) of Corollary 5.10).

## Depends on

- [Parameters of the admixture model](../params.md)
- [Admixture log-likelihood](../admixture-log-lik.md)

## Expansion

The proof follows the Hoadley-type argument for independent but not identically distributed observations: the normalized log-likelihood ratio is uniformly negative outside any $d$-neighbourhood of the set of parameters whose success probabilities $c_{i,m}$ agree with the true ones on average, and the parameter space is compact under the weighted metric $d$. Because the likelihood only sees the products $c_{i,m}$, consistency can only hold modulo the set $\mathcal M$ of near-equivalent parametrizations; the uniqueness criteria describe when the reparametrizations allowed by the simplex constraints collapse to label switching, as in the presence of "pure" individuals and anchoring markers.

## Sources

- Carola Sophia Heinzel, "Consistency and central limit results for the maximum likelihood estimator in the Admixture Model", *Theor. Popul. Biol.* 166 (2025), 70-79. <https://doi.org/10.1016/j.tpb.2025.10.001>
- Preprint version (the locators in this item follow its numbering): Carola Sophia Heinzel, *Consistency and central limit results for the maximum likelihood estimator in the admixture model*, arXiv (2025). Definition 2.1 (admixture model), Definition 2.3 (label switching), Theorem 1 (consistency), Corollaries 5.2, 5.3 (uniqueness; the printed Corollary 5.2 is corrected above), Corollary 5.10 (known allele frequencies). <https://doi.org/10.48550/arXiv.2507.19564>. The preprint defines $\mathcal M(\gamma)$ with "$\ge\gamma$", a misprint: its proof needs the limiting expected log-likelihood ratio to be strictly negative on $\{\min d(\cdot,\mathcal M)\ge\epsilon\}$, which holds only when $\mathcal M$ is the set of near-equivalent parameters, and its lead-in to Theorem 1 says the MLE tends towards a value with almost the same likelihood as the true parameters.
