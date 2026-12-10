# The implementation maps form a Galois connection

For a [generating function](generating-functions-and-implementation-maps.md) $\varphi$ on $X \times Y \times \mathbb R$, with inverse generating function $\psi$ and implementation maps $\Phi$ and $\Psi$, every $u \in B(X)$ and $v \in B(Y)$ satisfy

$$u \ge \Phi v \iff v \ge \Psi u.$$

So $\Phi$ and $\Psi$ form a Galois connection between the pointwise orders of the profiles, in the order-reversing sense: a buyer profile $u$ leaves no buyer type wanting to match with any seller type that must get $v$ exactly when $v$ leaves no seller type wanting to match with any buyer type that must get $u$.

## Depends on

- [Generating functions and implementation maps](generating-functions-and-implementation-maps.md)

## Proof depends on

None among these pages.

By the definition of $\Phi v$ as a supremum, $u \ge \Phi v$ means that $u(x) \ge \varphi(x, y, v(y))$ for all $x \in X$ and $y \in Y$. Fix $x$ and $y$. As $\psi(y, x, \cdot)$ is strictly decreasing and $\psi(y, x, \varphi(x, y, v(y))) = v(y)$,

$$u(x) \ge \varphi\big(x, y, v(y)\big) \iff \psi\big(y, x, u(x)\big) \le v(y).$$

So $u \ge \Phi v$ holds exactly when $\psi(y, x, u(x)) \le v(y)$ for all $x$ and $y$, which by the definition of $\Psi u$ means $v \ge \Psi u$.

## Sources

- Georg Nöldeke and Larry Samuelson, "The implementation duality", Econometrica 86 (2018), 1283–1324, Section 3.1, the equivalence (10) and the first part of Proposition 1 with its proof; read in the published article. <https://doi.org/10.3982/ECTA13307>
