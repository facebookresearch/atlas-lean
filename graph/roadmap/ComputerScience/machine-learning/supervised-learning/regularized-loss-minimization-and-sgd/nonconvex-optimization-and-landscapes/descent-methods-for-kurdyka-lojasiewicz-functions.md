# Convergence of descent methods for Kurdyka-Lojasiewicz functions

For functions with the Kurdyka–Łojasiewicz property, a sequence with sufficient decrease, a relative-error bound and a subsequence converging to a point, with the values converging to the value there, has finite length and converges to a critical point.

**Theorem (descent methods for Kurdyka–Łojasiewicz functions).** Let $f : \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ be proper and lower semicontinuous, with limiting subdifferential $\partial f$, and let $a, b > 0$. Let $(x_k)_{k \ge 0}$ satisfy, for all $k$:

- (H1) $f(x_{k+1}) + a \, \|x_{k+1} - x_k\|^2 \le f(x_k)$;
- (H2) there is $w_{k+1} \in \partial f(x_{k+1})$ with $\|w_{k+1}\| \le b \, \|x_{k+1} - x_k\|$;
- (H3) there are a subsequence $x_{k_j}$ and a point $\tilde x$ with $x_{k_j} \to \tilde x$ and $f(x_{k_j}) \to f(\tilde x)$.

Say that $f$ has the Kurdyka–Łojasiewicz property at $\tilde x$ if there are $\eta \in (0, +\infty]$, a neighborhood $U$ of $\tilde x$ and a continuous concave $\varphi : [0, \eta) \to [0, \infty)$, of class $C^1$ on $(0, \eta)$, with $\varphi(0) = 0$ and $\varphi' > 0$ on $(0, \eta)$, such that

$$
\varphi'\bigl( f(x) - f(\tilde x) \bigr) \, \operatorname{dist}\bigl( 0, \partial f(x) \bigr) \ge 1 \quad \text{for all } x \in U \text{ with } f(\tilde x) < f(x) < f(\tilde x) + \eta .
$$

If $f$ has this property at $\tilde x$, then

$$
\sum_{k=0}^{\infty} \|x_{k+1} - x_k\| < \infty ,
$$

$x_k \to \tilde x$, and $0 \in \partial f(\tilde x)$.

Consequently, if $f$ has the property at every point, as every proper lower semicontinuous function definable in an o-minimal structure does (in particular every semi-algebraic or globally subanalytic one), then every sequence satisfying (H1)–(H3) converges to a critical point. Hypothesis (H3) cannot be dropped, and it is not implied by (H1) and (H2): for the definable function $f(x) = 1/(1 + x^2)$ on $\mathbb{R}$, gradient descent from $x_0 > 0$ with a small step satisfies (H1) and (H2) but $x_k \to +\infty$. For bounded sequences (H3) holds, for instance, when $f$ is continuous on its domain, and the source verifies it for bounded sequences of the proximal, forward–backward and regularized Gauss–Seidel methods.

## Expansion

By (H1) and (H3) the values decrease to $f(\tilde x)$; once $f(x_k) = f(\tilde x)$, all later steps are zero by (H1). As long as $f(\tilde x) < f(x_k) < f(\tilde x) + \eta$ and $x_k \in U$, the step $x_k - x_{k-1}$ is not zero, because (H2) would give $0 \in \partial f(x_k)$, against the inequality above; at values at or above $f(\tilde x) + \eta$ even critical points are possible. For $x_k \in U$ with $f(\tilde x) < f(x_k) < f(\tilde x) + \eta$, concavity of $\varphi$ turns the sufficient-decrease condition into $\varphi(f(x_k) - f(\tilde x)) - \varphi(f(x_{k+1}) - f(\tilde x)) \ge \frac{a}{b} \frac{\|x_{k+1} - x_k\|^2}{\|x_k - x_{k-1}\|}$, which together with $2\sqrt{\alpha\beta} \le \alpha + \beta$ bounds the step lengths by a telescoping sum once the iterates stay in $U$; an induction started from a point of the subsequence in (H3) close to $\tilde x$ shows they do. Continuity of $\varphi$ at $0$ is what makes the telescoping sum finite. Pages needed: limiting subdifferentials, the Kurdyka–Łojasiewicz property and its validity for definable functions, the length-bound induction, and the verification of (H1)–(H3) for the forward–backward method.

## Depends on

- [Polyak–Łojasiewicz and quadratic-growth conditions](polyak-lojasiewicz-condition.md)

## Proof depends on

- [Polyak–Łojasiewicz and quadratic-growth conditions](polyak-lojasiewicz-condition.md)

## Sources

- H. Attouch, J. Bolte and B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame problems: proximal algorithms, forward-backward splitting, and regularized Gauss-Seidel methods*, Mathematical Programming 137, 91-129, 2013, Theorem 2.9. <https://doi.org/10.1007/s10107-011-0484-9>
