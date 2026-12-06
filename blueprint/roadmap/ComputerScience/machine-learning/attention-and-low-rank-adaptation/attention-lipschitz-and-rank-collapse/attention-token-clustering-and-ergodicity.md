# Token clustering in continuous-time spherical self-attention

Modeling layer-normalized residual self-attention as an interacting particle ODE on $\mathbb{S}^{d-1}$ proves convergence to a single cluster from almost every initialization for $d \ge 3$ and for extreme inverse temperatures $\beta$.

Consider $n \ge 2$ tokens $x_1(t), \dots, x_n(t) \in \mathbb{S}^{d-1}$ ($d \ge 2$) evolving under the continuous-time layer-normalized self-attention ODE (with identity query, key, and value projections and inverse temperature $\beta \ge 0$):

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)} \left( \frac{1}{Z_{\beta, i}(t)} \sum_{j=1}^{n} e^{\beta \langle x_i(t), x_j(t) \rangle} x_j(t) \right), \qquad Z_{\beta, i}(t) = \sum_{k=1}^{n} e^{\beta \langle x_i(t), x_k(t) \rangle},
$$

where $\mathbf{P}_x(y) = y - \langle x, y \rangle x$ projects onto the tangent space $T_x \mathbb{S}^{d-1}$, alongside its unnormalized gradient-flow variant (USA) replacing $Z_{\beta, i}$ by $n$.

Under the hypotheses of Geshkovski et al. (2025):

1. **Open-hemisphere clustering (Lemma 6.4).** Whenever all initial tokens $x_1(0), \dots, x_n(0)$ lie in a common open hemisphere of $\mathbb{S}^{d-1}$, all tokens converge exponentially to a single point $x^* \in \mathbb{S}^{d-1}$ as $t \to +\infty$ for every $\beta > 0$ and $d \ge 2$.
2. **Almost-every-start consensus regimes (Theorems 4.3, 5.1, and 6.1).** From Lebesgue-almost every initial configuration on $(\mathbb{S}^{d-1})^n$, all tokens converge to a single cluster $x^* \in \mathbb{S}^{d-1}$ as $t \to +\infty$ in each of the following proved regimes:
   - for every $\beta \ge 0$ whenever $d \ge 3$ (Theorem 6.1);
   - at high temperature (small inverse temperature $\beta \le C / n$, Theorem 4.3; or $\beta \le 1$ when $d = 2$) and at low temperature (large inverse temperature $\beta \ge C n^2$, Theorem 5.1).

The unnormalized system (USA) is the spherical gradient ascent $\dot{x}_i = \nabla_{x_i} E_\beta(x)$ on $(\mathbb{S}^{d-1})^n$ of the interaction energy $E_\beta(x) = (2\beta n)^{-1} \sum_{i,j} \exp(\beta x_i^\top x_j)$ for $\beta > 0$, and of $E_0(x) = (2n)^{-1} \sum_{i,j} x_i^\top x_j$ for $\beta = 0$; the energy is strictly increasing along non-stationary trajectories. (Metastable multi-cluster plateaus for large $\beta$ remain a motivating phenomenon studied as Problem 1 in Geshkovski et al.)

## Depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Picard iterates converge](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-iterates-converge.md)

## Proof depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Picard iterates converge](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-iterates-converge.md)

## Expansion

A complete expansion formalizes the spherical dynamical-systems analysis of Geshkovski et al. (2025):

1. **Well-posedness on $(\mathbb{S}^{d-1})^n$.** Verify that the projected vector field is smooth on the compact manifold $(\mathbb{S}^{d-1})^n$ and hence defines a unique global flow preserving $\|x_i(t)\|_2 = 1$.
2. **Gradient-flow structure and Łojasiewicz convergence.** For the unnormalized system (USA), show $\dot{x}_i = \nabla_{x_i} E_\beta(x)$ on $(\mathbb{S}^{d-1})^n$ with the normalization $(2\beta n)^{-1}$ ($\beta > 0$) or $(2n)^{-1}$ ($\beta = 0$) above (Geshkovski et al., Remark 3.7 for $\beta > 0$, and the energy $E_0$ of Appendix A for $\beta = 0$) and prove convergence to critical points via the real-analytic Łojasiewicz inequality.
3. **Eliminating non-consensus equilibria for $d \ge 3$ and extreme $\beta$ (Theorems 4.3, 5.1, 6.1 and Lemma 6.4).** Prove open-hemisphere contraction, show that for $d \ge 3$ every non-consensus critical point is a strict saddle with an unstable direction, and apply the stable manifold theorem to obtain almost-everywhere consensus.

## Background

- [Rank-one residual of token representations](attention-rank-one-residual-measure.md): discrete-depth rank-one residual measure for self-attention

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Remark 3.7, Sections 4–6 (Theorems 4.3, 5.1, 6.1 and Lemma 6.4), and Appendix A (the energy $E_0$). <https://doi.org/10.1090/bull/1863>
