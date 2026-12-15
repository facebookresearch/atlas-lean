# In-context learning prompt encoding and population risk

An in-context learning task draws a latent task parameter $w \sim \mathcal{D}_W$, packs $n$ input-label examples and a query token $x_{\mathrm{query}}$ into a prompt matrix $E$, and evaluates expected prediction risk across tasks and prompts.

Let $d \ge 1$ and $n \ge 1$ be integers, let $\mathcal{D}_W$ be a prior distribution over task parameters $w \in \mathbb{R}^d$ (for instance linear regression weights), and let $\mathcal{D}_X$ be a covariate distribution on $\mathbb{R}^d$.

In the noiseless model of Zhang, Frei, and Bartlett, given $w \sim \mathcal{D}_W$, the covariates $x_1, \dots, x_n, x_{\mathrm{query}}$ are i.i.d. $\mathcal{D}_X$ and independent of $w$, and the labels are $y_i = \langle w, x_i \rangle$ and $y_q = \langle w, x_q \rangle$ (writing $x_q = x_{\mathrm{query}}, y_q = y_{\mathrm{query}}$). An **in-context linear regression prompt** consists of the $n$ labeled demonstrations $(x_1, y_1), \dots, (x_n, y_n)$ and the query covariate, packed into the $(d + 1) \times (n + 1)$ prompt matrix

$$
E = \begin{pmatrix} x_1 & \cdots & x_n & x_{\mathrm{query}} \\ y_1 & \cdots & y_n & 0 \end{pmatrix} \in \mathbb{R}^{(d+1) \times (n+1)}.
$$

Given a sequence model $f_\theta : \mathbb{R}^{(d+1) \times (n+1)} \to \mathbb{R}$ predicting the masked bottom-right entry from $E$ with fixed parameters $\theta$ (no parameter updates at test time), its **in-context population risk** is

$$
\mathcal{R}_{\mathrm{ICL}}(\theta) = \mathbb{E}_{w \sim \mathcal{D}_W} \, \mathbb{E}_{(x_i, y_i), (x_{\mathrm{query}}, y_{\mathrm{query}})} \Bigl[ \bigl(f_\theta(E) - y_{\mathrm{query}}\bigr)^2 \Bigr].
$$

## Expansion

Statement prerequisites:

- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)

Proof prerequisites:

- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)

## Sources

- R. Zhang, S. Frei, and P. L. Bartlett, *Trained transformers learn linear models in-context*, Journal of Machine Learning Research 25(49) (2024), 1–55, Section 3.1, eq. (1), and Section 3.2, eq. (4). <https://jmlr.org/papers/v25/23-1042.html>
- J. von Oswald, E. Niklasson, E. Randazzo, J. Sacramento, A. Mordvintsev, A. Zhmoginov, and M. Vladymyrov, *Transformers learn in-context by gradient descent*, Proceedings of the 40th International Conference on Machine Learning (ICML 2023), PMLR 202, 35151–35174, Sections 2 and 3. <https://proceedings.mlr.press/v202/von-oswald23a.html>
