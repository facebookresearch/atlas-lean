# $(c, \eta)$-realizable loss and prediction function

In prediction with expert advice on the unit interval, a loss function is a function
$L : [0, 1] \times [0, 1] \to [0, \infty]$; when the outcome of a trial is $y$, the prediction $q$ costs $L(y, q)$.
A prediction function $\mathrm{pred}$ takes the number $n \ge 1$ of experts, a probability vector
$v = (v_1, \dots, v_n)$ on them ($v_i \ge 0$ and $\sum_{i=1}^n v_i = 1$) and their predictions
$x = (x_1, \dots, x_n) \in [0, 1]^n$, and returns a prediction $\mathrm{pred}(v, x) \in [0, 1]$. Given constants
$c > 0$ and $\eta > 0$, we call $L$ and $\mathrm{pred}$ *$(c, \eta)$-realizable* when

$$
L\big(y, \mathrm{pred}(v, x)\big) \le -c \ln \sum_{i=1}^n v_i e^{-\eta L(y, x_i)}
$$

holds for every number of experts $n \ge 1$, every vector of expert predictions $x \in [0, 1]^n$, every outcome
$y \in [0, 1]$ and every probability vector $v$ on the $n$ experts. Here $\ln$ is the
[real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md),
and $e^{x}$ the
[exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md),
with the conventions $e^{-\infty} = 0$ and $-\ln 0 = +\infty$.

## Depends on

- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

None.

## Sources

- M. Herbster and M. K. Warmuth, "Tracking the Best Expert", Machine Learning 32(2) (1998), 151–178, Section 2 (outcomes, predictions and loss functions, p. 155), Section 3, Figure 1 (where the constants $c$ and $\eta$ are positive, p. 156), and Section 4, Definition 1, credited there to Haussler et al. (1998) and Vovk (1998), p. 158. Definition 1 writes the loss on its left side with the prediction as first argument and the outcome as second; the definition above puts the outcome first, as Section 2 does for the loss of a trial (p. 155) and as the proof of Lemma 1 does in equation (12), p. 159. <https://doi.org/10.1023/A:1007424614876>
