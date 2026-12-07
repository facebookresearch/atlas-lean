# Exact equality of conditional correct and error decision-time distributions in unbiased DDM

In a constant-drift two-boundary Wiener diffusion model started at the exact midpoint between boundaries, the conditional first-passage time distributions given upper (correct) and lower (error) choices are identical.

**Theorem.** Let $(C, T)$ be the two-boundary Wiener diffusion decision process with separation $a > 0$, diffusion scale $s > 0$, constant drift $v \in \mathbb{R}$, and unbiased midpoint starting point $z = a/2$. Then the conditional laws of $T$ given $C = \mathrm{upper}$ and given $C = \mathrm{lower}$ are identical:

$$
\mathbb{E}\bigl[e^{-\theta T} \mid X_T = a\bigr] = \mathbb{E}\bigl[e^{-\theta T} \mid X_T = 0\bigr] = \mathbb{E}\bigl[e^{-\theta T}\bigr] = \frac{\cosh(va / (2s^2))}{\cosh\!\bigl(a\sqrt{v^2 + 2\theta s^2}/(2s^2)\bigr)}
$$

for every $\theta > 0$. In particular, for every $v \ne 0$, correct and error responses share identical mean decision times $\mathbb{E}[T \mid X_T = a] = \mathbb{E}[T \mid X_T = 0]$ (both equal to $\mathbb{E}[T]$) and identical moments of all orders.

**Derivation.** Evaluating the joint Laplace transforms at $z = a/2$ gives

$$
\mathbb{E}\bigl[e^{-\theta T}\mathbf{1}_{X_T = a}\bigr] = e^{va/(2s^2)}\,\frac{\sinh(\gamma(\theta)a/2)}{\sinh(\gamma(\theta)a)}, \qquad \mathbb{E}\bigl[e^{-\theta T}\mathbf{1}_{X_T = 0}\bigr] = e^{-va/(2s^2)}\,\frac{\sinh(\gamma(\theta)a/2)}{\sinh(\gamma(\theta)a)}.
$$

Dividing by the respective exit probabilities $\mathbb{P}(X_T = a) = e^{va/(2s^2)} / (2\cosh(va/(2s^2)))$ and $\mathbb{P}(X_T = 0) = e^{-va/(2s^2)} / (2\cosh(va/(2s^2)))$ cancels the exponential prefactors completely and leaves the same Laplace transform $\cosh(va/(2s^2)) / \cosh(\gamma(\theta)a/2)$, proving equality in distribution by uniqueness of Laplace transforms on $[0, \infty)$. (Breaking this symmetry to explain empirical slow or fast errors is commonly modeled by across-trial drift variability, starting-point variability, or time-varying boundaries.)

## Depends on

- [Wald exponential martingale and Laplace transforms of Wiener DDM first-passage times](ddm-wald-martingale-and-laplace-transform.md)
- [Choice probability and mean time in a diffusion decision](../../brain-and-cognitive-science/decisions/diffusion-choice-probability-and-mean-time.md)

## Proof depends on

- [Wald exponential martingale and Laplace transforms of Wiener DDM first-passage times](ddm-wald-martingale-and-laplace-transform.md)
- [Choice probability and mean time in a diffusion decision](../../brain-and-cognitive-science/decisions/diffusion-choice-probability-and-mean-time.md)

## Sources

- R. Bogacz, E. Brown, J. Moehlis, P. Holmes, and J. D. Cohen, "The physics of optimal decision making: a formal analysis of models of performance in two-alternative forced-choice tasks," *Psychological Review* 113(4) (2006), 700–765, "The Drift Diffusion Model". <https://doi.org/10.1037/0033-295X.113.4.700>
- R. D. Luce, *Response Times: Their Role in Inferring Elementary Mental Organization*, Oxford University Press, 1986, Ch. 8.
- R. Ratcliff and J. N. Rouder, "Modeling response times for two-choice decisions," *Psychological Science* 9(5) (1998), 347–356. <https://doi.org/10.1111/1467-9280.00067>
