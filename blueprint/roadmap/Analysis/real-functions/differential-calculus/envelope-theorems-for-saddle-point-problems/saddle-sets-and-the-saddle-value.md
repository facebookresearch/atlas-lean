# Saddle sets and the saddle value

Let $X$ and $Y$ be nonempty sets and $f : X \times Y \times [0,1] \to \mathbb{R}$, read as a zero-sum game in which player 1 chooses $x$ and receives $f(x,y,t)$ and player 2 chooses $y$ and receives $-f(x,y,t)$. A pair $(x^*, y^*)$ is a *saddle point of $f$ at $t$* if $x^* \in X$, $y^* \in Y$ and $(y^*, x^*)$ is a [saddle point](saddle-point-on-a-product-of-sets.md) of $(y, x) \mapsto f(x,y,t)$ on $Y \times X$; written out,

$$f(x, y^*, t) \le f(x^*, y^*, t) \le f(x^*, y, t) \qquad \text{for all } x \in X,\ y \in Y.$$

With infima and suprema taken in the extended reals $[-\infty, \infty]$, put $X^*(t) = \operatorname{Argmax}_{x \in X} \inf_{y \in Y} f(x,y,t)$, $Y^*(t) = \operatorname{Argmin}_{y \in Y} \sup_{x \in X} f(x,y,t)$ and $V(t) = \sup_{x \in X} \inf_{y \in Y} f(x,y,t)$. If $f$ has a saddle point at $t$, then:

1. $V(t) = \inf_{y \in Y} \sup_{x \in X} f(x,y,t)$, and $V(t) = f(x^*,y^*,t)$ is a real number for every saddle point $(x^*,y^*)$ at $t$;
2. the set of saddle points of $f$ at $t$ is exactly $X^*(t) \times Y^*(t)$.

$V(t)$ is then the *saddle value* of $f$ at $t$.

## Proof sketch

For a saddle point $(x^*,y^*)$, $\inf_y f(x^*,y,t) = f(x^*,y^*,t) = \sup_x f(x,y^*,t)$, so $\sup_x \inf_y f \ge f(x^*,y^*,t) \ge \inf_y \sup_x f$, and with $\sup \inf \le \inf \sup$ all three are equal; hence $x^* \in X^*(t)$ and $y^* \in Y^*(t)$. Conversely, for $x' \in X^*(t)$ and $y' \in Y^*(t)$, $f(x',y',t) \ge \inf_y f(x',y,t) = V(t) = \sup_x f(x,y',t)$ $\ge f(x',y',t)$, which gives the saddle inequalities. The exchange of saddle-point coordinates in the product structure is equivalently given by Mathlib's [IsSaddlePointOn.swap_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SaddlePoint.lean#L52 "IsSaddlePointOn.swap_left") and [IsSaddlePointOn.swap_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SaddlePoint.lean#L57 "IsSaddlePointOn.swap_right"); the converse inclusion and the finiteness over the reals are proved here.

## Depends on

- [Saddle point on a product of sets](saddle-point-on-a-product-of-sets.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.4, the definitions and the facts stated there (p. 594); the source cites Rockafellar (1970) for the product structure of the saddle set.
