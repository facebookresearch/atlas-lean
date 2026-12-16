# Multiaccurate predictors

Let $X$ be a measurable space of individuals and let $D$ be a probability law on $X \times \{0,1\}$, pairs of an individual and its label. Let $p : X \to [0,1]$ be a predictor, let $\mathcal{C}$ be a collection of auditors $c : X \to [-1,1]$, and let $\alpha$ be a real number. Assume that for every $c \in \mathcal{C}$ the weighted residual $(x,y) \mapsto c(x)\,(y - p(x))$ is integrable under $D$. Then $p$ is **$\alpha$-multiaccurate** with respect to $\mathcal{C}$ precisely when

$$
\big| \mathbb{E}_{(x,y) \sim D}\big[c(x)\,(y - p(x))\big] \big| \le \alpha \quad \text{for every } c \in \mathcal{C}.
$$

## Sources

- U. Hebert-Johnson, M. P. Kim, O. Reingold, G. N. Rothblum, "Multicalibration: Calibration for the (Computationally-Identifiable) Masses", ICML (2018), arXiv:1711.08513.
- M. P. Kim, A. Ghorbani, J. Zou, "Multiaccuracy: Black-Box Post-Processing for Fairness in Classification", AIES (2019), arXiv:1805.12317.
