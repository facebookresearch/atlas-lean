# Coleman monotone Euler-operator equilibrium

In a stochastic growth economy distorted by an income tax, where planning methods fail, the operator that updates a consumption function through the Euler equation is monotone, and its unique fixed point in a natural class is the unique recursive competitive equilibrium.

**Setting.** Shocks $z$ follow a Markov chain on a finite set $Z$ with transition probabilities $\pi(z'\mid z)$. Output is $f(k,z)$ with $f(\cdot,z)$ strictly increasing, strictly concave, continuous on $[0,\infty)$ and of class $C^1$ on $(0,\infty)$, $f(0,z)=0$, $f_k(0^+,z)=\infty$ and $f_k(\infty,z)=0$. Utility $u$ is strictly increasing, strictly concave, $C^1$ on $(0,\infty)$ with $u'(0^+)=\infty$, and $\beta\in(0,1)$. Income is taxed at rate $\tau(k,z)\in[0,1)$, rebated lump sum, and the after-tax marginal product $(1-\tau(k,z))f_k(k,z)$ is continuous and decreasing for $k>0$. Let $\mathcal{A}$ be the set of continuous $c:(0,\infty)\times Z\to\mathbb{R}$ with $0<c(k,z)\le f(k,z)$ such that both $c(\cdot,z)$ and $f(\cdot,z)-c(\cdot,z)$ are nondecreasing. For $c\in\mathcal{A}$, $(Ac)(k,z)$ is the $\xi\in(0,f(k,z))$ solving

$$
u'(\xi)=\beta\sum_{z'\in Z}\pi(z'\mid z)\,u'\big(c(k',z')\big)\big(1-\tau(k',z')\big)f_k(k',z'),\qquad k'=f(k,z)-\xi.
$$

**Theorem (Coleman 1991).** $A$ is well defined, maps $\mathcal{A}$ into itself and is monotone: $c\le c'$ pointwise implies $Ac\le Ac'$. It has a unique fixed point $c^*$ in $\mathcal{A}$, the iterates $A^mf$ decrease pointwise to $c^*$, and $c^*$ is the consumption function of the unique recursive competitive equilibrium in this class.

## Depends on

None.

## Proof depends on

None.

## Expansion

- For fixed $(k,z)$ the left side of the Euler equation is strictly decreasing in $\xi$ and the right side is increasing in $\xi$, with the Inada conditions and the continuity of $f(\cdot,z)$ at $0$, which makes $c(k',z')\le f(k',z')$ tend to $0$ with $k'$, giving a unique crossing, so $A$ is well defined and preserves $\mathcal{A}$.
- Raising $c$ lowers the right side for every $\xi$, which moves the crossing up, so $A$ is monotone; since $Af\le f$, the iterates from $f$ decrease to a limit that is a fixed point; that this limit is positive needs a separate argument.
- Uniqueness follows from a concavity-type argument on the ratio of two fixed points, exploiting decreasing after-tax marginal product.
- Fixed points correspond to recursive equilibria via the household Euler and transversality conditions.

## Sources

- [Coleman, Equilibrium in a production economy with an income tax, International Finance Discussion Papers 366 (1989), circulated version of Econometrica 59 (1991)](https://doi.org/10.17016/ifdp.1989.366)
