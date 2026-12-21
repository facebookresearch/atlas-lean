# A real direction for the logarithmic gradient

Let $H$ be a real polynomial in $n\ge 1$ variables, and let $w\in(\mathbb C\setminus\{0\})^n$ satisfy $H(w)=0$ and $\nabla H(w)\ne 0$. Let $K\subseteq\mathbb C^n$ be the [tangent space](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/tangent-spaces-of-algebraic-sets/tangent-space-poly.md) at $w$ of the hypersurface $H=0$, with $H$ viewed as a polynomial over $\mathbb C$: the complex subspace of vectors $\xi$ with $\sum_{j=1}^n\partial_jH(w)\,\xi_j=0$. Let $L=\{(it_1w_1,\dots,it_nw_n):t\in\mathbb R^n\}$. If $K$ and $L$, viewed as real subspaces of $\mathbb C^n\cong\mathbb R^{2n}$, do not together span $\mathbb C^n$, then the logarithmic gradient

$$G=(w_j\,\partial_j H(w))_{j=1}^n$$

can be written as $G=\gamma v$ with $\gamma\in\mathbb C\setminus\{0\}$ and $v\in\mathbb R^n$.

## Depends on

- [Tangent space of a hypersurface](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/tangent-spaces-of-algebraic-sets/tangent-space-poly.md)

## Proof depends on

None.

## Proof outline

Since $\nabla H(w)\ne 0$, $K$ is a complex hyperplane, of real dimension $2n-2$, and since every $w_j\ne 0$, $L$ has real dimension $n$. If they do not span $\mathbb C^n$, they meet in a subspace of real dimension at least $(2n-2)+n-(2n-1)=n-1$. The real-linear bijection $\xi\mapsto(\xi_j/w_j)_{j=1}^n$ of $\mathbb C^n$, the differential at $w$ of a branch of the logarithm, carries $L$ onto $i\mathbb R^n$ and $K$ onto the complex hyperplane $\{\eta:\sum_jG_j\eta_j=0\}$. So that hyperplane contains $n-1$ linearly independent vectors $iy$ with $y\in\mathbb R^n$. Writing $G=a+ib$ with $a,b\in\mathbb R^n$, the vector $iy$ lies in the hyperplane exactly when $a\cdot y=0$ and $b\cdot y=0$. Hence the real matrix with rows $a$ and $b$ has rank at most one. Since $\nabla H(w)\ne 0$ and every $w_j\ne 0$, $G\ne 0$, so the rank is exactly one: $a$ and $b$ are real multiples of one nonzero real vector $v$, and $G=\gamma v$ with $\gamma\ne 0$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, the logarithmic gradient, printed p. 175, and the proof of Theorem 6.44(b), printed pp. 176–177, from the dimension count of the tangent spaces to "Thus $(\nabla_{\log}Q)(w)$ is a multiple of a real vector $v$ whenever $w$ is a minimal point with $(\nabla Q)(w)\ne 0$." <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
