# VC classes are adversarially robustly learnable, but only improperly

Some classes of VC dimension one are not robustly PAC learnable by any proper learner, yet every class of finite VC dimension is robustly PAC learnable by an improper learner, with sample complexity at most exponential in the VC dimension.

**Theorem (VC classes are robustly learnable, and some only improperly).** Let $\mathcal{X}$ be an instance space, $\mathcal{H} \subseteq \{0, 1\}^{\mathcal{X}}$ a hypothesis class, and $\mathcal{U} : \mathcal{X} \to 2^{\mathcal{X}}$ a perturbation set with $x \in \mathcal{U}(x)$. The robust risk of $h$ under a distribution $D$ on $\mathcal{X} \times \{0,1\}$ is

$$
R_{\mathcal{U}}(h; D) = \mathbb{P}_{(x, y) \sim D}\bigl[ \exists z \in \mathcal{U}(x) : h(z) \ne y \bigr],
$$

and the realizable setting assumes $\inf_{h \in \mathcal{H}} R_{\mathcal{U}}(h; D) = 0$. A learner is proper if it always outputs an element of $\mathcal{H}$.

1. (A proper-learning obstruction.) There exist a class $\mathcal{H}$ with $\operatorname{vc}(\mathcal{H}) \le 1$ and a perturbation set $\mathcal{U}$, for instance metric balls $\mathcal{U}(x) = \{ z : \rho(x, z) \le \gamma \}$ in $\mathbb{R}^d$, such that no proper learner robustly PAC learns $\mathcal{H}$ with respect to $\mathcal{U}$ in the realizable setting; in particular robust empirical risk minimization over $\mathcal{H}$ fails for this pair.
2. (Improper learnability.) For every class with $1 \le \operatorname{vc}(\mathcal{H}) < \infty$, every $\mathcal{U}$ and all $\varepsilon, \delta \in (0, \tfrac12)$, there is an improper learner that, in the realizable setting, outputs a predictor with $R_{\mathcal{U}} \le \varepsilon$ with probability at least $1 - \delta$ from a number of samples

$$
\mathcal{M}_{\mathrm{RE}}(\varepsilon, \delta; \mathcal{H}, \mathcal{U}) = O\Bigl( \frac{\operatorname{vc}(\mathcal{H}) \operatorname{vc}^*(\mathcal{H})}{\varepsilon} \log\Bigl( \frac{\operatorname{vc}(\mathcal{H}) \operatorname{vc}^*(\mathcal{H})}{\varepsilon} \Bigr) \log\frac1\varepsilon + \frac1\varepsilon \log\frac1\delta \Bigr),
$$

where $\operatorname{vc}^*(\mathcal{H})$ is the dual VC dimension. Since $\operatorname{vc}^*(\mathcal{H}) < 2^{\operatorname{vc}(\mathcal{H}) + 1}$ and $\log(1/\varepsilon) \ge \log 2$, this is at most $2^{O(\operatorname{vc}(\mathcal{H}))} \frac1\varepsilon \log^2\frac1\varepsilon + O\bigl( \frac1\varepsilon \log\frac1\delta \bigr)$. An agnostic version follows by a reduction.

Item 1 is an existence statement about one class and one perturbation set; for many other pairs proper learners do succeed. Classes of VC dimension zero contain a single hypothesis on the relevant domain and are learned trivially.

## Expansion

The negative result builds a class of VC dimension one whose robust loss class, the set of functions $(x, y) \mapsto \max_{z \in \mathcal{U}(x)} \mathbf{1}\{h(z) \ne y\}$, has unbounded VC dimension on carefully placed perturbation balls, so that every proper learner can be forced to err. The improper learner runs robust empirical risk minimization on subsamples, combines the resulting predictors by a majority vote over a sample compression scheme of size roughly $\operatorname{vc}(\mathcal{H}) \operatorname{vc}^*(\mathcal{H})$, and uses compression-based generalization bounds; the dual VC dimension enters through the size of the vote. Pages needed: robust PAC learning and the robust loss class, the proper-learning counterexample, sample compression schemes and their generalization bound, and the bound on the dual VC dimension.

## Depends on

- [Adversarial robust risk and Lipschitz-margin certificates](../adversarial-robust-risk-and-lipschitz-margin-certificates.md)

## Proof depends on

- [Adversarial robust risk and Lipschitz-margin certificates](../adversarial-robust-risk-and-lipschitz-margin-certificates.md)

## Sources

- O. Montasser, S. Hanneke and N. Srebro, *VC classes are adversarially robustly learnable, but only improperly*, Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 2512-2530, 2019; numbering of arXiv:1902.04217v2, Theorems 1 and 4 and Corollary 5. <https://arxiv.org/abs/1902.04217v2>
