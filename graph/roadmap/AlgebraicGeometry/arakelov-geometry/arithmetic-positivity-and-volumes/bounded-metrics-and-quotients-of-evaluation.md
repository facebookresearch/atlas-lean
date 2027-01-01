# Bounded metrics and quotients of evaluation

Let $K$ be an algebraically closed valued field, $X$ a nonempty projective variety over $K$ and $L$ an ample line bundle. A metric here assigns a norm to each $K$-line $L_x$ for $x\in X(K)$, continuously in local frames. Use the product norms on powers, so $\|v^{\otimes n}\|=\|v\|^n$.

Use the following projective boundedness convention. For some $a>0$ and sections $t_0,\ldots,t_N$ of $L^a$ giving a closed immersion into projective space, there are constants $0<c\le C$ with

$$c\le\max_i\|t_i(x)\|\le C\qquad(x\in X(K)).$$

Equivalently the ratio to the reference metric normalized by $\max_i\|t_i(x)\|_{\rm ref}=1$ lies between two positive constants, taking the $a$-th root on $L$.

For a positive integer $n$ for which global sections span $L^n$ at every point, the evaluation quotient on $L_x^n$ is

$$Q_{n,x}(w)=\inf\{\|s\|_{\sup}:s\in H^0(X,L^n),\ s(x)=w\},\qquad
\|s\|_{\sup}=\sup_{y\in X(K)}\|s(y)\|.$$

On $L_x$ use the root $v\mapsto Q_{n,x}(v^{\otimes n})^{1/n}$. The infimum need not be assumed attained.

## Depends on

- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Is Ample Line](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Closed immersion of schemes](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)
- [Projective Space](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md)
- [Globally Generated](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/curve-vector-bundles/globally-generated.md), for the spanning condition on $L^n$.
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Metrized line](../adelic-metrics-and-heights/valued-line-fibres/metrized-line.md), here evaluated on rational points.

## Proof depends on

None; these are conventions.

## Expansion

Compare this boundedness convention with the one in the source before identifying them. For fixed coordinates, normalize the reference metric by dividing the original norm on $L_x$ by $(\max_i\|t_i(x)\|)^{1/a}$. The common scaling of all coordinates cancels any initial choice of fibre norm.

## Sources

- Shouwu Zhang, *Positive Line Bundles on Arithmetic Varieties*, for the section criterion and comparison problem.
