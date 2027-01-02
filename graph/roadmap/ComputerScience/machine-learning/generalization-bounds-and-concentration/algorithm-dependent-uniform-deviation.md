# Algorithm-dependent two-sided uniform deviation

Let $\mathcal X$ be a measurable space, let $Z=\mathcal X\times\{-1,1\}$ with the label set given its discrete sigma-algebra, and let $P$ be a probability law on $Z$. Fix an integer $m\ge 1$, a confidence parameter $0<\delta<1$, and a measurable loss $\ell:\mathbb R\times\{-1,1\}\to[0,1]$. A deterministic learner assigns a measurable score function $h_T:\mathcal X\to\mathbb R$ to each ordered sample $T\in Z^m$. For a score function $h$, write $L_P(h)=\mathbb E_{(X,Y)\sim P}[\ell(h(X),Y)]$ and, for $S=((x_i,y_i))_{i=1}^m$, write $\widehat L_S(h)=m^{-1}\sum_{i=1}^m\ell(h(x_i),y_i)$. The infimum variant of the algorithm-dependent two-sided uniform deviation is

$$
\epsilon_{\mathrm{unif\text{-}alg}}(m,\delta)=\inf_{\substack{B\subseteq Z^m\ \text{measurable}\\P^{\otimes m}(B)\ge 1-\delta}}\ \sup_{S,T\in B}\bigl|L_P(h_T)-\widehat L_S(h_T)\bigr|.
$$

The same retained family $B$ determines both the samples used for evaluation and the samples whose learner outputs are evaluated. The infimum need not be attained. If there is a least threshold for which some such family witnesses the bound, that threshold equals the displayed infimum.

## Depends on

- [Expected risk](risk.md)
- [Empirical risk](empirical-risk.md)

## Proof depends on

None.

## Sources

- Vaishnavh Nagarajan and J. Zico Kolter, "Uniform convergence may be unable to explain generalization in deep learning", NeurIPS (2019), arXiv:1902.04742v4, Definition 3.3.
