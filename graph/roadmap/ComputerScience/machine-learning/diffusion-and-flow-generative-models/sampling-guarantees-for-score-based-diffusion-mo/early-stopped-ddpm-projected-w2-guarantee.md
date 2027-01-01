# Early-stopped DDPM guarantee in Wasserstein distance after projection onto a ball

There is a universal constant $C_3 > 0$ such that the following holds. Under the hypotheses of the [early-stopped DDPM guarantee in total variation](early-stopped-ddpm-total-variation-guarantee.md), let $B$ be the right-hand side of its bound on $\mathrm{TV}(p_{T - t}, q_t)$. For $R_0 > 0$ let $\Pi_{R_0} \colon \mathbb{R}^d \to \mathbb{R}^d$ be the projection onto the closed ball $B(0, R_0)$, $\Pi_{R_0}(x) = x$ for $\|x\| \le R_0$ and $\Pi_{R_0}(x) = R_0\, x/\|x\|$ otherwise. Then for every $R_0 \ge R$,

$$
W_2\bigl((\Pi_{R_0})_\# p_{T - t},\, q\bigr) \le C_3 \bigl( R_0 \sqrt{B} + R_0\, e^{-R_0} \bigr) + \varepsilon_{W_2},
$$

where $W_2$ is the [Wasserstein distance of order $2$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md) and $(\Pi_{R_0})_\# p_{T - t}$ is the law of the projected output.

## Remarks

Corollary 6 of the source (Section 3.2, p. 7) is the asymptotic form: for the output projected onto $B(0, R_0)$ with $R_0 = \widetilde\Theta(R)$, the same choice of $t$ and the step size of its Theorem 2, $\widetilde\Theta(d^3 R^8 (R \vee \sqrt d)^4/\varepsilon^{12})$ steps and a score error of $\widetilde O(\varepsilon_{\mathrm{TV}})$ give a $W_2$ distance from $q$ of at most $\varepsilon$. Its proof (Appendix B.5, p. 19) gives $W_2$ a third of the error budget, $\varepsilon_{W_2} = \varepsilon/3$, and takes $\varepsilon_{\mathrm{TV}}$ of order $\varepsilon^2/R^2$ up to logarithms.

## Depends on

- [Early-stopped DDPM guarantee in total variation for compactly supported data](early-stopped-ddpm-total-variation-guarantee.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Early-stopped DDPM guarantee in total variation for compactly supported data](early-stopped-ddpm-total-variation-guarantee.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Projection onto a ball does not increase the Wasserstein distance of order 2](projection-onto-a-ball-contracts-w2.md)
- [Data-processing inequality for total variation](../../../../InformationTheory/information-inequalities/strong-data-processing-and-dobrushin-s-coefficie/total-variation-dist-comp-le-self.md)

## Expansion

The proof (Appendix B.5) splits $W_2((\Pi_{R_0})_\# p_{T - t}, q) \le W_2((\Pi_{R_0})_\# p_{T - t}, (\Pi_{R_0})_\# q_t) + W_2((\Pi_{R_0})_\# q_t, q)$. The second term is at most $W_2(q_t, q) \le \varepsilon_{W_2}$, since $\Pi_{R_0}$ is $1$-Lipschitz and fixes the support of $q$. For the first, both laws are supported in $B(0, R_0)$, and the source bounds $W_2$ by total variation through Rolland (2022, Lemma 9), $W_2 \lesssim R_0 \sqrt{\mathrm{TV}} + R_0 e^{-R_0}$ for such laws, and then uses $\mathrm{TV}((\Pi_{R_0})_\# p_{T - t}, (\Pi_{R_0})_\# q_t) \le \mathrm{TV}(p_{T - t}, q_t) \le B$. That bound of $W_2$ by total variation for laws on a ball has no page in the graph; a good expansion adds one from a settled source.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, ICLR 2023, Section 3.2, Corollary 6, p. 7, and its proof, Appendix B.5, p. 19, with Rolland (2022, Lemma 9) as cited there (P. T. V. Rolland, *Predicting in uncertain environments: methods for robust machine learning*, PhD thesis, 2022). <https://par.nsf.gov/servlets/purl/10502932> In arXiv:2209.11215v3 it is Corollary 5.
