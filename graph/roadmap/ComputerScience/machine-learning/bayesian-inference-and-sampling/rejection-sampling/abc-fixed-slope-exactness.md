# Exactness of kernel-weighted ABC adjustment at a fixed slope

Fix an observed summary $s_0\in\mathbb R^q$, simulated summaries $s_1,\ldots,s_n\in\mathbb R^q$ and a nonnegative kernel $K$ supported on $[0,\varepsilon]$, with $\varepsilon\ge 0$. Write $w_i=K(\lVert s_i-s_0\rVert)$ and $W=\sum_i w_i$. For real parameters $t_i$ and a fixed slope $b\in\mathbb R^q$, the adjusted sample consists of the pairs

$$
(t_i-b^\top(s_i-s_0),w_i).
$$

At $b=0$ this is exactly the unnormalized kernel rejection ABC sample $(t_i,w_i)$. The equality of weighted samples also holds when $W=0$, in which case no normalized draw is defined.

Let $P_s$ be a specified conditional law of the parameter given summary $s$ throughout the window $\lVert s-s_0\rVert\le\varepsilon$. Suppose $P_s$ is the law of $g(s)+e$, where $g$ is real-valued and $e$ has the same probability law on $\mathbb R$ throughout the window. For $w_i>0$, let $Q_i(b)$ be the law of $t-b^\top(s_i-s_0)$ for $t$ of law $P_{s_i}$. Then

$$
\sum_{i:w_i>0} w_i Q_i(b) = W P_{s_0}
\quad\Longleftrightarrow\quad
g(s_i)-g(s_0)=b^\top(s_i-s_0)\quad\text{for every }i\text{ with }w_i>0.
$$

If $g(s)=\alpha+\beta^\top(s-s_0)$ with $\alpha\in\mathbb R$ and $\beta\in\mathbb R^q$, each $Q_i(\beta)$ equals $P_{s_0}$, regardless of the positive weights. No moment assumption on $e$ is needed.

## Depends on

- [Rejection ABC](abc-rejection-target-law-and-zero-tolerance-disc.md): the tolerance window
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)

## Expansion

The remaining prerequisite is a criterion for a finite mixture of translates of a real probability law to equal that law.

## Sources

The two pages under **Depends on** supply the window and push-forward conventions only. The fixed-slope exactness criterion is derived here.
