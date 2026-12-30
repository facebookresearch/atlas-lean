# Mixed forward–backward error

Let $D \subseteq \mathbb R$, let $f : D \to \mathbb R$ be a target function and $\hat f : D \to \mathbb R$ a computed function. Let $x \in D$ and let $\varepsilon, \eta \ge 0$. The computed value $\hat f(x)$ has *mixed forward–backward error at most $(\varepsilon, \eta)$* if there are real numbers $\Delta x$, a perturbation of the input, and $\Delta y$, a perturbation of the output, with

$$
x + \Delta x \in D, \qquad \hat f(x) + \Delta y = f(x + \Delta x), \qquad |\Delta y| \le \varepsilon |f(x)|, \qquad |\Delta x| \le \eta |x| .
$$

So $\hat f(x)$ is, up to a relatively small output perturbation, the exact value at a relatively small input perturbation.

## Depends on

None.

## Expansion

A good expansion starts by checking the definition against §1.5, equation (1.2), p. 7, of the book cited below: the setting of real functions of a real variable, the two relative bounds and the quantities they are relative to. It then says how the notion compares with the [forward and backward errors](forward-error-backward-error-and-conditioning-interface.md): the case $\varepsilon = 0$ bounds the backward error, and the case $\eta = 0$ bounds the forward error. A form with norms for maps between normed spaces needs a source of its own.

## Sources

- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, §1.5, equation (1.2), p. 7 (not read; unverified).
