# Thompson aggregator and recursive utility

Let $\ell^\infty_+$ be the nonnegative bounded real sequences $x = (x_t)_{t\in\mathbb{N}}$ with the sup norm $\|x\|_\infty$, let $\pi x = x_0$ and
$\sigma x = (x_{t+1})_{t\in\mathbb{N}}$, and let

$$X = \{x \in \ell^\infty_+ : \inf_t x_t > 0\},$$

the consumption streams bounded away from zero; $\sigma X \subseteq X$. For $0 < a < b$ the order interval $[a\mathbf 1, b\mathbf 1]$ is the set of $x$ with
$a \le x_t \le b$ for all $t$; every $x \in X$ lies in some order interval, and $\sigma$ maps each order interval into itself.

A *Thompson aggregator* is a function $W : \mathbb{R}_+ \times \mathbb{R}_+ \to \mathbb{R}_+$ such that

- (W1) $W$ is continuous and nondecreasing in each argument, and $W(0, 0) = 0$;
- (W2) there is a continuous $f : \mathbb{R}_+ \to \mathbb{R}_+$ with $W(x, f(x)) \le f(x)$ for all $x$;
- (W3) $W$ is concave in its second argument at $0$: $W(x, \alpha y) \ge \alpha W(x, y) + (1 - \alpha)W(x, 0)$ for all $\alpha \in [0, 1]$ and $x, y \ge 0$;
- (W4) $W(x, 0) > 0$ for every $x > 0$.

A *recursive utility* for $W$ on $X$ is a function $u : X \to \mathbb{R}_+$ with

$$u(x) = W\bigl(\pi x, u(\sigma x)\bigr)\qquad\text{for all } x \in X .$$

## Depends on

None.

## Proof depends on

None.

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Section 4, Assumption 4.1 with footnotes 19–20, Definition 4.1 and the space $X$ (printed pp.1133–1135).
