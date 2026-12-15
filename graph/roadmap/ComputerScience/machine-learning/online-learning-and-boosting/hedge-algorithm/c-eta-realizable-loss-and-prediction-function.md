# $(c, \eta)$-realizable loss and prediction function

In prediction with expert advice on the unit interval, a loss function is a function
$L : [0, 1] \times [0, 1] \to [0, \infty]$; on a trial with outcome $y$, a prediction $q$ incurs the loss $L(y, q)$.
A prediction function $\mathrm{pred}$ maps, for each number $n \ge 1$ of experts, a weight tuple
$v \in [0, 1]^n$ of total weight $\sum_{i=1}^n v_i = 1$ and the predictions $x = (x_1, \dots, x_n) \in [0, 1]^n$ of
the experts to a prediction $\mathrm{pred}(v, x) \in [0, 1]$. For constants $c > 0$ and $\eta > 0$, the loss
function $L$ and the prediction function $\mathrm{pred}$ are *$(c, \eta)$-realizable* if

$$
L\big(y, \mathrm{pred}(v, x)\big) \le -c \ln \sum_{i=1}^n v_i e^{-\eta L(y, x_i)}
$$

for all $n \ge 1$, all examples $(x, y) \in [0, 1]^n \times [0, 1]$ and all weight tuples $v \in [0, 1]^n$ of total
weight $1$. Here $\ln$ is the
[real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md),
and $e^{x}$ the
[exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md),
with the conventions $e^{-\infty} = 0$ and $-\ln 0 = +\infty$.

## Remarks

*The order of the arguments.* Definition 1 reads: "A loss function $L$ and prediction function $\mathbf{pred}$ are
$(c, \eta)$-realizable for the constants $c$ and $\eta$ if
$L(\mathbf{pred}(\boldsymbol{v}, \boldsymbol{x}), y) \le -c \ln \sum_{i=1}^n v_i e^{-\eta L(y, x_i)}$, for all
$n \in \mathbf{Z}^+$, all examples $(\mathbf{x}, y) \in [0, 1]^n \times [0, 1]$, and all weight tuples
$\mathbf{v} \in [0, 1]^n$ of total weight 1." (Section 4, p. 158). Its left side puts the prediction first, while
Section 2 writes the loss of a trial with the outcome first, "On trial $t$ the loss of the algorithm $A$ is
$L(y_t, \hat y_t)$" (p. 155), as does the proof of Lemma 1, equation (12) (p. 159); the definition above follows that
order.

## Depends on

- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Sources

- M. Herbster and M. K. Warmuth, "Tracking the Best Expert", Machine Learning 32(2) (1998), 151–178, Section 2 (outcomes, predictions and loss functions, p. 155) and Section 4, Definition 1, credited there to Haussler et al. (1998) and Vovk (1998), p. 158. <https://doi.org/10.1023/A:1007424614876>
