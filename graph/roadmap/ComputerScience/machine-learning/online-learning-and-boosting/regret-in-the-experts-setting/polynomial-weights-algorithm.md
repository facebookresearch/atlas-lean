# Multiplicative weights (polynomial weights) algorithm

Let $X$ be a finite set of $n$ experts, $\eta \in \mathbb{R}$ a learning rate and $\ell_0, \ell_1, \ldots \in \mathbb{R}^X$ the loss vectors. The multiplicative weights algorithm (also called polynomial weights, or the prod algorithm) keeps weights $w_0(i) = 1$ and updates $w_{t+1}(i) = w_t(i)\,(1 - \eta\,\ell_t(i))$ after observing the loss vector $\ell_t$. The round-$t$ output is the vector with entries $p_t(i) = w_t(i) / \sum_j w_t(j)$, read as $0$ when the total weight is $0$. When $X$ is nonempty and every factor $1 - \eta\,\ell_t(i)$ is positive, for instance when $0 \le \eta \le 1/2$ and the losses lie in $[-1,1]$ (every factor is then at least $1/2$), the weights stay positive and each $p_t$ is a probability distribution on $X$. Without those conditions the output need not be a probability distribution. For $\eta = 0$ the weights never change.

## Depends on

None.

## Remarks

The source's claims beyond the statement above. Blum and Mansour state the algorithm for losses in $[0,1]$ and present it as the extension of Randomized Weighted Majority, which on binary losses multiplies the weight of an action by $1 - \eta$ when its loss is $1$ and leaves it unchanged otherwise (Section 4.3, the Randomized Weighted Majority and Polynomial Weights algorithms). Arora, Hazan and Kale state their algorithm for $\eta \le 1/2$ and costs in $[-1,1]$ (Figure 1 and Theorem 2.1), and note that the Hedge algorithm of Freund and Schapire multiplies by $\exp(-\eta\,\ell_t(i))$ in place of $1 - \eta\,\ell_t(i)$ (Section 2.1, Eq. (2.6)).

## Sources

- Sanjeev Arora, Elad Hazan and Satyen Kale, "The Multiplicative Weights Update Method: a Meta-Algorithm and Applications", Theory of Computing 8, 2012, Figure 1, Theorem 2.1 and Section 2.1.
- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4, Section 4.3 (read in the authors' copy).
- `Cslib.MachineLearning.PolynomialWeights.weight`, `polynomialWeights`, `weight_pos`, `polynomialWeights_nonneg` and `sum_polynomialWeights` in `CSLibExt/MachineLearning/PolynomialWeights.lean` at `753c9eb2b4d7`, for the general real recurrence, the zero-denominator convention and positivity.
