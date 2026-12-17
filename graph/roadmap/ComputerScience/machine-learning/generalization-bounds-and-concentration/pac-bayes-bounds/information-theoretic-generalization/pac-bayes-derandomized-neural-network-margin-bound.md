# PAC-Bayes derandomized spectral-Frobenius margin bound

Combining the Gaussian PAC-Bayes sharpness bound with a layer-wise perturbation lemma yields a deterministic margin generalization bound for depth-$d$ ReLU networks controlled by spectral and Frobenius norms.

Consider a depth-$d$ ($d \ge 1$) feedforward ReLU network $f_w : \mathbb{R}^{n_0} \to \mathbb{R}^k$ with weight matrices $W_1, \dots, W_d$, where $h$ bounds the number of output units of every layer, the last layer included ($k \le h$), and the input dimension $n_0$ is separate from $h$; inputs are supported on the ball $\|x\|_2 \le B$ ($B > 0$).

For any margin threshold $\gamma > 0$ and confidence parameter $\delta \in (0, 1)$, with probability at least $1 - \delta$ over an i.i.d. training sample $S$ of size $m \ge 1$, every weight tuple $w = (W_1, \dots, W_d)$ with $\prod_{i=1}^d \|W_i\|_2 > 0$ satisfies

$$
L_0(f_w) \le \hat{L}_\gamma(f_w) + O\!\left( \sqrt{ \frac{B^2 d^2 h \log(d h) \bigl(\prod_{i=1}^d \|W_i\|_2^2\bigr) \sum_{i=1}^d \dfrac{\|W_i\|_F^2}{\|W_i\|_2^2} + \log\!\left(\dfrac{d m}{\delta}\right)}{\gamma^2 m} } \right),
$$

where $L_0(f_w) = \mathbb{P}\bigl(f_w(x)[y] \le \max_{j \ne y} f_w(x)[j]\bigr)$ is the expected loss with margin $0$ (a tie with another class counts as an error) and $\hat{L}_\gamma(f_w)$ is the empirical fraction of training examples with margin at most $\gamma$.

Unlike the randomized Gaussian PAC-Bayes bound, this bound applies to the deterministic predictor $f_w$ itself by bounding the event $\max_{\|x\|_2 \le B} \|f_{w+u}(x) - f_w(x)\|_\infty < \gamma / 4$ under $u \sim \mathcal{N}(0, \sigma^2 I)$.

## Remarks

- The page assumes $h \ge 2$; the source has $h > 0$.

## Depends on

- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)
- [Gaussian PAC-Bayes sharpness generalization bound](pac-bayes-gaussian-sharpness-bound.md)

## Proof depends on

- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)
- [Gaussian PAC-Bayes sharpness generalization bound](pac-bayes-gaussian-sharpness-bound.md)

## Expansion

A complete expansion formalizes the two-step derandomization of Neyshabur, Bhojanapalli, and Srebro (2018):

1. **Layer-wise perturbation lemma (Lemma 2).** Prove by induction on depth $d$ that perturbing weights $W_i$ by $U_i$ with $\|U_i\|_2 \le \frac{1}{d} \|W_i\|_2$ changes the ReLU network output on $\|x\|_2 \le B$ by at most $e B \bigl(\prod_i \|W_i\|_2\bigr) \sum_i \|U_i\|_2 / \|W_i\|_2$.
2. **Gaussian matrix operator-norm tail and PAC-Bayes derandomization (Lemma 1 and Theorem 1).** Balance all layer spectral norms by homogeneity ($\beta = (\prod_i \|W_i\|_2)^{1/d}$), choose perturbation variance $\sigma$ so $\Pr_u[\sup_x \|f_{w+u}(x) - f_w(x)\|_\infty > \gamma/4] \le 1/2$, and apply a union bound over a discrete grid of $\beta$ values to the Gaussian PAC-Bayes bound.

- Prove that for any predictor $f_w : X \to \mathbb{R}^k$ with parameters $w$, any distribution $P$ on parameters independent of the training data and any $\gamma, \delta > 0$, with probability at least $1 - \delta$ over a training set of size $m$, for every $w$ and every random perturbation $u$ with $\mathbb{P}_u\bigl[\max_{x \in X} \|f_{w+u}(x) - f_w(x)\|_\infty < \gamma/4\bigr] \ge 1/2$, $L_0(f_w) \le \hat L_\gamma(f_w) + 4\sqrt{\bigl(\mathrm{KL}(w + u \,\|\, P) + \ln(6m/\delta)\bigr)/(m-1)}$ (Neyshabur, Bhojanapalli and Srebro, 2018, arXiv:1707.09564v2, Lemma 1, p. 3, proof in Section 4, pp. 6–7).
- Prove that for a depth-$d$ ReLU network $f_w$, every input $\|x\|_2 \le B$ and every perturbation $u = (U_1, \dots, U_d)$ with $\|U_i\|_2 \le \frac{1}{d}\|W_i\|_2$, $\|f_{w+u}(x) - f_w(x)\|_2 \le e B \bigl(\prod_{i=1}^d \|W_i\|_2\bigr)\sum_{i=1}^d \|U_i\|_2/\|W_i\|_2$ (Neyshabur, Bhojanapalli and Srebro, 2018, arXiv:1707.09564v2, Lemma 2, p. 3, proof in Section 4, pp. 7–8).
- Prove that a matrix $U$ with at most $h$ rows and columns and independent $\mathcal N(0, \sigma^2)$ entries satisfies $\mathbb{P}[\|U\|_2 > t] \le 2h\,e^{-t^2/(2h\sigma^2)}$ (used without proof in Neyshabur, Bhojanapalli and Srebro, 2018, arXiv:1707.09564v2, proof of Theorem 1, p. 4, citing J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput. Math. 12 (2012), 389–434).
- Prove that if every $W_i$ has at most $h$ rows and columns, every $\|W_i\|_2 = \beta$ with $\beta^d \ge \gamma/(2B)$, and $|\beta - \tilde\beta| \le \beta/d$, then for $u \sim \mathcal N(0, \sigma^2 I)$ with $\sigma = \gamma \big/ \bigl(42\, d B \tilde\beta^{d-1} \sqrt{h \ln(4hd)}\bigr)$, with probability at least $1/2$, $\max_{\|x\|_2 \le B} \|f_{w+u}(x) - f_w(x)\|_2 \le e^2 d B \tilde\beta^{d-1} \sigma \sqrt{2h\ln(4dh)} \le \gamma/4$ (stated without proof in Neyshabur, Bhojanapalli and Srebro, 2018, arXiv:1707.09564v2, proof of Theorem 1, equation (3), p. 4, with the range restriction of p. 5 and the matrix sizes of p. 6).
- Prove that for $u \sim \mathcal N(0, \sigma^2 I)$ and the prior $P = \mathcal N(0, \sigma^2 I)$ on the parameter space, $\mathrm{KL}(w + u \,\|\, P) \le |w|^2/(2\sigma^2)$, where $|w|^2 = \sum_{i=1}^d \|W_i\|_F^2$ (used without proof in Neyshabur, Bhojanapalli and Srebro, 2018, arXiv:1707.09564v2, proof of Theorem 1, p. 4).
- Prove that if every $\|W_i\|_2 = \beta$ and $|\beta - \tilde\beta| \le \beta/d$, then for $\sigma = \gamma \big/ \bigl(42\, d B \tilde\beta^{d-1} \sqrt{h \ln(4hd)}\bigr)$, $|w|^2/(2\sigma^2) = \dfrac{42^2 d^2 B^2 \tilde\beta^{2d-2} h \ln(4hd)}{2\gamma^2} \sum_{i=1}^d \|W_i\|_F^2 \le O\bigl(B^2 d^2 h \ln(dh)\,\gamma^{-2} \prod_{i=1}^d \|W_i\|_2^2 \sum_{i=1}^d \|W_i\|_F^2/\|W_i\|_2^2\bigr)$ (Neyshabur, Bhojanapalli and Srebro, 2018, arXiv:1707.09564v2, proof of Theorem 1, p. 4).

## Sources

- B. Neyshabur, S. Bhojanapalli, and N. Srebro, *A PAC-Bayesian approach to spectrally-normalized margin bounds for neural networks*, Sixth International Conference on Learning Representations (ICLR 2018), Theorem 1, Lemma 1, and Lemma 2. <https://openreview.net/forum?id=Skz_WfbCZ>
- arXiv:1707.09564v2 (2018), read; published as B. Neyshabur, S. Bhojanapalli and N. Srebro, Sixth International Conference on Learning Representations (ICLR 2018).
