# The Fixed-share algorithm

Let $n \ge 2$ be a number of experts, as the $\frac{1}{n-1}$ of the Fixed-share update needs, let
$L : [0, 1] \times [0, 1] \to [0, \infty)$ be a loss function with finite values and let $\mathrm{pred}$ be a prediction
function, which turns a probability vector $v$ on the experts and their predictions $x \in [0, 1]^n$ into a
prediction $\mathrm{pred}(v, x) \in [0, 1]$, as in [$(c, \eta)$-realizable loss and prediction
function](c-eta-realizable-loss-and-prediction-function.md). The parameters are $\eta > 0$, $c > 0$ and
$\alpha \in [0, 1]$; the steps below do not use $c$, which matters only through the choice of the prediction function
(for $L$ and $\mathrm{pred}$ to be $(c, \eta)$-realizable). On a sequence $S = ((x_1, y_1), \dots, (x_\ell, y_\ell))$ of examples, where $x_t \in [0, 1]^n$ holds
the predictions of the experts on trial $t$ and $y_t \in [0, 1]$ is its outcome, the Fixed-share algorithm $A$ keeps a
weight $w^s_{t,i}$ for each expert $i$, initialized to $w^s_{1,1} = \dots = w^s_{1,n} = 1/n$, and on each trial $t$:

1. *Prediction.* With $W_t = \sum_{i=1}^n w^s_{t,i}$ and $v_{t,i} = w^s_{t,i}/W_t$, it predicts
   $\hat y_t = \mathrm{pred}(v_t, x_t)$.
2. *Loss update.* Once the outcome $y_t$ is revealed, it sets, for each expert $i$,
   $w^m_{t,i} = w^s_{t,i} e^{-\eta L(y_t, x_{t,i})}$, the [Hedge weight update](update.md) with the losses
   $L(y_t, x_{t,i})$, where $e^{x}$ is the
   [exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md).
3. *Fixed-share update.* With $\mathrm{pool} = \sum_{i=1}^n \alpha w^m_{t,i}$, it sets, for each expert $i$,

    $$
    w^s_{t+1,i} = (1 - \alpha) w^m_{t,i} + \frac{1}{n - 1}\big(\mathrm{pool} - \alpha w^m_{t,i}\big).
    $$

The algorithm's total loss on $S$ is $L(S, A) = \sum_{t=1}^\ell L(y_t, \hat y_t)$. The
source takes a loss function with values in $[0, \infty]$; the definition takes finite values, a special case.

## Depends on

- [$(c, \eta)$-realizable loss and prediction function](c-eta-realizable-loss-and-prediction-function.md)
- [Hedge weight update](update.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Proof depends on

None.

## Sources

- M. Herbster and M. K. Warmuth, "Tracking the Best Expert", Machine Learning 32(2) (1998), 151–178, Section 2 (examples, loss functions and the loss $L(S, A)$ of an algorithm, p. 155) and Section 3, Figure 1 (the Fixed-share algorithm, with positive parameters $\eta$ and $c$ and a parameter $\alpha \in [0, 1]$, initialization, prediction (2), Loss Update (3) and Fixed-share Update (4)), p. 156. <https://doi.org/10.1023/A:1007424614876>
