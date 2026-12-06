# Symmetry reduction and closed-form flow for the two-point logistic capstone

For $x_1 = (1,1), y_1 = +1$ and $x_2 = (1,-1), y_2 = -1$ initialized at $w(0) = (0,0)$, logistic gradient flow remains on $w_1(t) = 0$ with $w_2(t)$ solving $w_2(t) + e^{w_2(t)} - 1 = 2t$ and diverging to $+\infty$.

Consider the two-point dataset $x_1 = (1, 1)$ with $y_1 = +1$ and $x_2 = (1, -1)$ with $y_2 = -1$ in $\mathbb{R}^2$, and the unnormalized logistic loss

$$
\mathcal{L}(w_1, w_2) = \log\bigl(1 + e^{-(w_1 + w_2)}\bigr) + \log\bigl(1 + e^{w_1 - w_2}\bigr).
$$

Let $w(t) = (w_1(t), w_2(t))$ be the logistic gradient flow $\dot{w}(t) = -\nabla \mathcal{L}(w(t))$ with $w(0) = (0, 0)$.

1. **Reflection invariance.** The signed margins are $y_1 \langle w, x_1 \rangle = w_1 + w_2$ and $y_2 \langle w, x_2 \rangle = -w_1 + w_2$, so $\mathcal{L}(-w_1, w_2) = \mathcal{L}(w_1, w_2)$ for all $(w_1, w_2) \in \mathbb{R}^2$. Along the axis $w_1 = 0$,

    $$
    \frac{\partial \mathcal{L}}{\partial w_1}(0, w_2) = -\frac{1}{1 + e^{w_2}} + \frac{1}{1 + e^{w_2}} = 0, \qquad \frac{\partial \mathcal{L}}{\partial w_2}(0, w_2) = -\frac{2}{1 + e^{w_2}}.
    $$

    By global uniqueness of solutions for the globally Lipschitz gradient flow, $w_1(t) = 0$ for every $t \ge 0$.

2. **Exact implicit solution and divergence.** The second coordinate satisfies $\dot{w}_2(t) = 2 / (1 + e^{w_2(t)})$ with $w_2(0) = 0$. Separating variables $(1 + e^{w_2})\, dw_2 = 2\, dt$ gives the exact implicit relation

    $$
    w_2(t) + e^{w_2(t)} - 1 = 2t \qquad \text{for all } t \ge 0.
    $$

    Because $u \mapsto u + e^u - 1$ is strictly increasing on $[0, \infty)$ and satisfies $e^u - 1 \le u + e^u - 1 \le 2(e^u - 1)$ for all $u \ge 0$, every $t > 0$ satisfies $w_2(t) > 0$ and the explicit sandwich bound

    $$
    \log(1 + t) \le w_2(t) \le \log(1 + 2t),
    $$

    so $w_2(t) \to +\infty$ as $t \to +\infty$. (For the averaged loss $\frac{1}{2}\mathcal{L}$, replace $2t$ by $t$ throughout, giving $w_2(t) + e^{w_2(t)} - 1 = t$ and $\log(1 + t/2) \le w_2(t) \le \log(1 + t)$.)

## Depends on

- [Derivative of the softplus function](../../logistic-regression-and-support-vector-machines/has-deriv-at-log-one-add-exp.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)
- [Gradient flow for empirical logistic loss](gradient-flow-for-empirical-logistic-loss.md)

## Proof depends on

- [Derivative of the softplus function](../../logistic-regression-and-support-vector-machines/has-deriv-at-log-one-add-exp.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)
- [Gradient flow for empirical logistic loss](gradient-flow-for-empirical-logistic-loss.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society (2012), Chapters 1 and 2 (separation of variables and Picard–Lindelöf uniqueness for autonomous ODEs). <https://doi.org/10.1090/gsm/140>
- K. Lyu and J. Li, *Gradient descent maximizes the margin of homogeneous neural networks*, Eighth International Conference on Learning Representations (ICLR 2020), Section 4.4, Theorem 4.4, Theorem A.8, and Remark A.2 (with $L = 1$ for linear models under logistic gradient flow). <https://openreview.net/forum?id=SJeLIgBKPS>
