# A real direction for the logarithmic gradient

Let $H$ be a real polynomial in $n\ge 1$ variables, and let $w\in(\mathbb C\setminus\{0\})^n$ satisfy $H(w)=0$ and $\nabla H(w)\ne 0$. If the real tangent spaces at $w$ of the hypersurface $\{H=0\}$ and of the [log-modulus fibre](log-modulus-fibre.md) $T_{\ell(w)}$ do not together span $\mathbb C^n$, viewed as a real vector space of dimension $2n$, then the logarithmic gradient

$$G=(w_j\,\partial_j H(w))_{j=1}^n$$

can be written as $G=\gamma v$ with $\gamma\in\mathbb C\setminus\{0\}$ and $v\in\mathbb R^n$.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)

## Proof depends on

- [Regular level sets are locally parametrized by immersions](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-parametrization.md)

## Proof outline

The two tangent spaces have real dimensions $2n-2$ and $n$, so if they do not span $\mathbb C^n$ they meet in a subspace of dimension at least $n-1$. A branch of the logarithm near $w$ carries them to the tangent spaces at $\log w$ of $\log\{H=0\}$, the complex hyperplane with normal $G$, and of $\log T_{\ell(w)}$, which is $i\mathbb R^n$. So the hyperplane contains $n-1$ linearly independent vectors $iy$ with $y\in\mathbb R^n$. Writing $G=a+ib$ with $a,b\in\mathbb R^n$, the vector $iy$ lies in the hyperplane exactly when $a\cdot y=0$ and $b\cdot y=0$. Hence the real matrix with rows $a$ and $b$ has rank one, and $a$ and $b$ are real multiples of one nonzero real vector $v$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, the logarithmic gradient, printed p. 175, and the proof of Theorem 6.44(b), printed pp. 176–177, from the dimension count of the tangent spaces to "Thus $(\nabla_{\log}Q)(w)$ is a multiple of a real vector $v$ whenever $w$ is a minimal point with $(\nabla Q)(w)\ne 0$." <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
