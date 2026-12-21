# Linear convergence of gradient descent under the Polyak–Łojasiewicz inequality

Let $E$ be a real Hilbert space, let $0 < \mu \le L$, and let $f : E \to \mathbb{R}$ be differentiable with $L$-Lipschitz gradient. Let $x^*$ be a global minimizer of $f$, and suppose the Polyak–Łojasiewicz inequality $2\mu\,(f(x) - f(x^*)) \le \|\nabla f(x)\|^2$ holds for every $x$. Then gradient descent $x_{k+1} = x_k - \frac1L\nabla f(x_k)$ from any $x_0$ satisfies $f(x_k) - f(x^*) \le (1 - \mu/L)^k\,(f(x_0) - f(x^*))$ for every $k$. Convexity is not assumed.

Proof. The descent lemma with step $-\nabla f(x_k)/L$ gives $f(x_{k+1}) \le f(x_k) - \frac{1}{2L}\|\nabla f(x_k)\|^2 \le f(x_k) - \frac{\mu}{L}(f(x_k) - f(x^*))$; subtract $f(x^*)$ and iterate.

## Sources

- H. Karimi, J. Nutini and M. Schmidt, "Linear convergence of gradient and proximal-gradient methods under the Polyak–Łojasiewicz condition", ECML PKDD 2016, <https://arxiv.org/abs/1608.04636>, inequality (3) and Theorem 1
