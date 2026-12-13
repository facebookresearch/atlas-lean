# Optimal policy of KL-regularized reward maximization

Let $X$ and $Y$ be finite types of
prompts and responses, $Y$ with a σ-algebra in which every singleton is measurable, $\rho$ a
probability mass function on $X$, $r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ a
reference policy, a map assigning to each prompt $x$ a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $\beta > 0$. For a prompt $x$ and a probability mass
function $\delta$ on $Y$, let
$J_x(\delta) = \sum_{y} \delta(y)\, r(x, y) - \beta\,
\mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))$ (`promptObjective`), and let
$J_\beta(\pi) = \sum_x \rho(x)\, J_x(\pi(\cdot \mid x))$ be the KL-regularized reward objective of
a policy $\pi$ (`objective`), where $\mathrm{KL} \in [0, \infty]$ is the Kullback–Leibler divergence
of the laws on $Y$ and the arithmetic is that of $[-\infty, \infty]$, with
$0 \cdot (\pm\infty) = 0$.
Let $Z(x) = \sum_{y} \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$ (`partitionFunction`) and
let $\pi_r(\cdot \mid x)$ (`optimalPolicy`) be the probability mass function on $Y$ with
$\pi_r(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta} / Z(x)$. Then:

1. $Z(x) > 0$ for every prompt $x$, and $\pi_r$ has the stated values;
2. for every prompt $x$ and every probability mass function $\delta$ on $Y$,
   $J_x(\delta) = \beta \log Z(x) - \beta\, \mathrm{KL}(\delta \,\|\, \pi_r(\cdot \mid x))$, where
   $\log$ is the natural logarithm; both sides are $-\infty$ exactly when $\delta$ charges a
   response $y$ with $\pi_{\mathrm{ref}}(y \mid x) = 0$;
3. $J_x(\delta) \le \beta \log Z(x)$, with equality if and only if $\delta = \pi_r(\cdot \mid x)$,
   so $\pi_r(\cdot \mid x)$ is the unique maximizer of $J_x$, with maximal value
   $\beta \log Z(x)$;
4. a policy $\pi$ maximizes $J_\beta$ over all policies if and only if
   $\pi(\cdot \mid x) = \pi_r(\cdot \mid x)$ for every prompt $x$ with $\rho(x) > 0$;
5. $\pi_r(y \mid x) > 0$ if and only if $\pi_{\mathrm{ref}}(y \mid x) > 0$.

## Remarks

The source's claims beyond the statement above. Rafailov and coauthors write: "Even if we use the MLE estimate $r_\phi$ of the ground-truth reward function $r^*$, it is still expensive to estimate the partition function $Z(x)$ [17, 15], which makes this representation hard to utilize in practice." (Section 4, p. 4).

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), doi:10.52202/075280-2338, Section 4, equation (4), and Appendix A.1 of the supplementary material (derivation via Gibbs' inequality). [publisher page](https://proceedings.neurips.cc/paper_files/paper/2023/hash/a85b405ed65c6477a4fe8302b5e06ce7-Abstract-Conference.html)
- M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, Proceedings of the 27th International Conference on Artificial Intelligence and Statistics (AISTATS 2024), PMLR 238, Appendix A.1 (existence and uniqueness of the regularized argmaximum, with the identity above for a finite set). [publisher page](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html)
