# When fixed-slope kernel adjustment gives the target law

In approximate Bayesian computation (ABC), fix an observed summary $s_0\in\mathbb R^q$, simulated summaries $s_1,\ldots,s_n\in\mathbb R^q$ and a tolerance $\varepsilon\ge 0$.
Let $K$ be a nonnegative real-valued kernel supported on $[0,\varepsilon]$. Write $w_i=K(\lVert s_i-s_0\rVert)$ and $W=\sum_{i=1}^n w_i$.
For real parameter values $t_i$ and a fixed slope $b\in\mathbb R^q$, the adjusted sample consists of the pairs

$$
\bigl(t_i-b^\top(s_i-s_0),w_i\bigr).
$$

At $b=0$ these are exactly the unnormalized kernel rejection ABC pairs $(t_i,w_i)$, even when $W=0$.

For every $s$ with $\lVert s-s_0\rVert\le\varepsilon$, fix a conditional law $P_s$ of the real parameter given summary $s$.
Suppose $P_s$ is the law of $g(s)+e$, where $g$ is real-valued and the error $e$ has the same probability law throughout the window. No moments of $e$ are required.
For each $i$ with $w_i>0$, let $Q_i(b)$ be the law of $t-b^\top(s_i-s_0)$ when $t$ has law $P_{s_i}$. Then

$$
\sum_{i:w_i>0} w_i Q_i(b)=W P_{s_0}
\quad\Longleftrightarrow\quad
g(s_i)-g(s_0)=b^\top(s_i-s_0)\text{ for every }i\text{ with }w_i>0.
$$

If $W=0$, both measures vanish and the condition is vacuous, but there is no normalized draw.
If $g(s)=\alpha+\beta^\top(s-s_0)$ throughout the window, with $\alpha\in\mathbb R$ and $\beta\in\mathbb R^q$, then $Q_i(\beta)=P_{s_0}$ for every $i$ with $w_i>0$, regardless of the positive weights.

## Depends on

- [Rejection ABC](abc-rejection-target-law-and-zero-tolerance-disc.md): the tolerance window
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [A positive finite mixture of translates cannot fix a law nontrivially](a-positive-finite-mixture-of-translates-cannot-fix-a-law-nontrivially.md)

## Sources

The two pages under **Depends on** supply the window and push-forward conventions only (not read; unverified). The fixed-slope exactness criterion is derived here.
