# Multiplicative weights (polynomial weights) algorithm

Let $X$ be a finite set of experts, $\eta \in \mathbb{R}$ a learning rate and $\ell_0, \ell_1, \dots : X \to \mathbb{R}$ loss vectors. The multiplicative weights algorithm (also called polynomial weights, or the prod algorithm) keeps weights $w_0(i) = 1$ and updates $w_{t+1}(i) = w_t(i)\,(1 - \eta\,\ell_t(i))$ after observing the loss vector $\ell_t$. In round $t$ it plays $p_t(i) = w_t(i) / \sum_{j \in X} w_t(j)$, read as $0$ when the total weight $\sum_{j} w_t(j)$ is $0$.

## Related topics

- [Hedge weight update](../hedge-algorithm/update.md): the Hedge update multiplies each expert's weight by $e^{-\eta \ell_i}$.

## Sources

- Sanjeev Arora, Elad Hazan and Satyen Kale, "The Multiplicative Weights Update Method: a Meta-Algorithm and Applications", Theory of Computing 8, 2012, 121–164, Figure 1, stated there for $\eta \le 1/2$ and losses in $[-1, 1]$.
- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4, Section 4.3, the Polynomial Weights algorithm, stated there for losses in $[0, 1]$.
- The definition for every real learning rate and all real losses is introduced here.
