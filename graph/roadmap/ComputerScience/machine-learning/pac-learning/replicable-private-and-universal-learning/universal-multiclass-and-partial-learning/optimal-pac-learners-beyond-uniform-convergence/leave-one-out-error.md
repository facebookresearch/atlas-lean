# Leave-one-out error

Let $X$ be a set of inputs, $Y$ a set of labels and $n$ a nonnegative integer. A learner $A$ maps each ordered sample of $n$ examples in $X \times Y$ to a predictor from $X$ to $Y$.

Given $S = ((x_1,y_1),\ldots,(x_{n+1},y_{n+1}))$, write $S_{-i}$ for the sample obtained by deleting the example at index $i$ and keeping the others in order. The **leave-one-out error** is the fraction of examples misclassified when each is held out in turn:

$$
\mathrm{LOO}_A(S) = \frac{1}{n+1} \sum_{i=1}^{n+1} \mathbf{1}\big[A(S_{-i})(x_i) \ne y_i\big].
$$

When $n = 0$, the predictor trained on the empty sample is tested on the sole example.

## Sources

- I. Aden-Ali, Y. Cherapanamjeri, A. Shetty, N. Zhivotovskiy, "Optimal PAC Bounds without Uniform Convergence", FOCS (2023), arXiv:2304.09167, Section 2.2 (Assumptions 2.1 and 2.3, Remark 2.2) (not read; unverified).
