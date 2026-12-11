# Best-fit tropical hyperplane and tropical volume

**Setting.** Work in the tropical projective torus $\mathbb{R}^e/\mathbb{R}\mathbf{1}$ with $e \ge 2$, written $e = n + 2$ for $n \in \mathbb{N}$, using arbitrary real representatives, max-plus arithmetic ($a \oplus b = \max(a,b)$, $a \odot b = a + b$) and the tropical metric

$$d_{\mathrm{tr}}(u,v) = \max_{k,l}\big|u_k - v_k - u_l + v_l\big| = \max_i(u_i - v_i) - \min_i(u_i - v_i).$$

Distance to a tropical hyperplane is $d_{\mathrm{tr}}(u,\mathcal H)=\inf_{x\in\mathcal H}d_{\mathrm{tr}}(u,x)$; these distances and hyperplane membership are independent of adding a constant to a representative.

A **tropical hyperplane** is the set of $x$ at which $\max_i(x_i - v_i)$ is attained at least twice, for some $v \in \mathbb{R}^e$; it is the Stiefel tropical linear space of an $(e-1)\times e$ tropical matrix, i.e. the tropical linear space of the tropical Plücker vector $\omega \mapsto \mathrm{tdet}(A_\omega)$. For an $e\times e$ tropical matrix $A$, with $\mathrm{tdet}\,A = \max_{\sigma\in S_e}\sum_i a_{i\sigma(i)}$ attained at any chosen maximizing permutation $\sigma_{\mathrm{opt}}$, the **tropical volume** is the gap between the best and second-best permutation,

$$\mathrm{tvol}\,A = \mathrm{tdet}\,A - \max_{\tau \ne \sigma_{\mathrm{opt}}}\sum_i a_{i\tau(i)} \ \ge 0.$$

A distinct permutation tied with $\sigma_{\mathrm{opt}}$ is included in the second maximum and gives tropical volume zero.

**Theorem (best-fit hyperplane).** Let $D^{(1)},\dots,D^{(e)} \in \mathbb{R}^e/\mathbb{R}\mathbf{1}$, with $e \ge 2$, and let $A$ have arbitrary representatives of these points as its rows. Repeated points and ties are allowed. Then, for every choice of maximizing permutation $\sigma_{\mathrm{opt}}$,

$$\min_{\mathcal{H}\ \text{tropical hyperplane}}\ \sum_{j=1}^e d_{\mathrm{tr}}\big(D^{(j)}, \mathcal{H}\big) = \mathrm{tvol}\,A,$$

and a minimizing hyperplane can be chosen Stiefel-spanned by $e-1$ of the data points. More precisely, there is a row $r$ such that the hyperplane with parameter $v_k=-\mathrm{tdet}(A_{\widehat r,\widehat k})$, where $A_{\widehat r,\widehat k}$ deletes row $r$ and column $k$, has summed distance $\mathrm{tvol}\,A$, and every tropical hyperplane has summed distance at least $\mathrm{tvol}\,A$.

## Sources

- Ruriko Yoshida, Leon Zhang and Xu Zhang, "Tropical principal component analysis and its application to phylogenetics", arXiv:1710.02682 (2017), Section 2 (tropical linear spaces, Blue and Red Rules, ultrametrics and tree metrics), Section 3.1 (tropical volume, tropical singularity lemma, best-fit hyperplane theorem) and Section 4 (tropical polytope PCA and its mixed-integer formulation), <https://doi.org/10.48550/arXiv.1710.02682>. Published version: Bulletin of Mathematical Biology 81 (2018) 568–597, <https://doi.org/10.1007/s11538-018-0493-4>.
