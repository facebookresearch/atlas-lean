
# Aggregate output is strictly concave in the queues

In the [assignment economy with coordination frictions](assignment-economy-with-coordination-frictions.md), assume that $x_{m,n}$ is strictly increasing in the worker's type $m \in \{0, 1, \dots, M\}$ for every firm type $n$, that is $0 = x_{0,n} < x_{1,n} < \cdots < x_{M,n}$. Then aggregate output $Y$ is strictly concave on the nonnegative queue arrays $[0, \infty)^{M \times N}$: for all $q \ne q'$ there and all $\lambda \in (0, 1)$,

$$Y\bigl(\lambda q + (1 - \lambda) q'\bigr) > \lambda\, Y(q) + (1 - \lambda)\, Y(q').$$

## Depends on

- [Assignment economy with coordination frictions](assignment-economy-with-coordination-frictions.md)

## Proof depends on

- [Aggregate output as a weighted sum of exponentials of the queues](output-as-a-weighted-sum-of-exponentials.md): it writes

    $$Y(q) = \sum_n \nu_n x_{M,n} - \sum_{n} \sum_{m} c_{m,n}\, \varphi(Q_{m,n})$$

    with $\varphi(t) = e^{-t}$ and $c_{m,n} = \nu_n (x_{m,n} - x_{m-1,n}) > 0$ by strict monotonicity ($x_{1,n} > x_{0,n} = 0$ included), where each $Q_{m,n}$ is a linear function of $q$. The rest of the proof uses only the power series of the exponential. *Step 1:* $e^w > 1 + w$ for every real $w \ne 0$. If $w > 0$, the series $e^w = \sum_{k \ge 0} w^k/k!$ has nonnegative terms and $w^2/2 > 0$. If $w \le -1$, then $1 + w \le 0 < e^w$. If $-1 < w < 0$, put $s = -w \in (0, 1)$; then $e^{s} = \sum_k s^k/k! < \sum_k s^k = 1/(1 - s)$, the inequality being strict at $k = 2$, so $e^{w} = 1/e^{s} > 1 - s = 1 + w$. *Step 2:* $\varphi$ is strictly convex. For $a \ne z$, Step 1 with $w = z - a$ gives

    $$\varphi(a) = \varphi(z) e^{z - a} > \varphi(z)(1 + z - a) = \varphi(z) + \varphi'(z)(a - z),$$

    where $\varphi'(z) = -\varphi(z)$. For $a \ne b$ and $z = \lambda a + (1 - \lambda) b$ with $\lambda \in (0, 1)$, both $a$ and $b$ differ from $z$; adding $\lambda$ times the inequality at $a$ to $1 - \lambda$ times the one at $b$ gives $\lambda \varphi(a) + (1 - \lambda) \varphi(b) > \varphi(z)$, since $\lambda (a - z) + (1 - \lambda)(b - z) = 0$. For $a = b$ equality holds. *Step 3:* if $q \ne q'$, then some $q_{m,n} \ne q'_{m,n}$, and since $q_{m,n} = Q_{m,n} - Q_{m+1,n}$ some $Q_{m',n} \ne Q'_{m',n}$. Each $Q$ is linear in $q$, so

    $$Q_{m,n}(\lambda q + (1 - \lambda) q') = \lambda Q_{m,n}(q) + (1 - \lambda) Q_{m,n}(q'),$$

    and Step 2 gives, term by term, $c_{m,n} \varphi$ of the mixture $\le$ the mixture of the values, strictly for $(m', n)$. Since $c > 0$ and $Y$ is a constant minus the sum of these terms, the strict inequality for $Y$ follows.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): the proof of Proposition 1 in the Appendix, which proves strict concavity through the negative definiteness of the Hessian of the revenue function; this page proves it from the regrouped output formula of the proof of Proposition 3 instead. The source assumes the production function nonnegative and increasing in each argument, and its footnote 11 refers to strict monotonicity; this page states the condition explicitly as strict monotonicity on $\{0, 1, \dots, M\}$ with $x_{0,n} = 0$, which includes $x_{1,n} > 0$.
