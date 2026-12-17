# Best essential-supremum approximation under a Lipschitz bound

Let $f\in L^\infty(\mathbb R^d;\mathbb R)$ for Lebesgue measure, $d\ge1$. For $L\ge0$ write $\mathcal L_L$ for the bounded real functions with Lipschitz constant at most $L$. Then

$$
 \min_{g\in\mathcal L_L}\|f-g\|_\infty=\frac{D_L}{2},\qquad D_L=\operatorname*{ess\,sup}_{y,z}\big(|f(y)-f(z)|-L|y-z|\big)_+.
$$

The pairwise essential supremum is with respect to **product** Lebesgue measure. One minimizing continuous function is the midpoint of the two essential envelopes

$$
 u_L(x)=\operatorname*{ess\,sup}_y(f(y)-L|x-y|),\qquad l_L(x)=\operatorname*{ess\,inf}_y(f(y)+L|x-y|).
$$

Consequently the distance from $f$ to the bounded uniformly continuous real functions is $\tfrac12\lim_{r\downarrow0}\omega(r)$, where $\omega(r)=\operatorname*{ess\,sup}_{|y-z|<r}|f(y)-f(z)|$ with the same pairwise convention. The limit is zero exactly when the class of $f$ has a bounded uniformly continuous representative. Both distance formulas are unchanged by modifying $f$ on a null set.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): at $p=\infty$, the input is an equivalence class modulo Lebesgue-null sets; the competitors are bounded functions satisfying $|g(x)-g(y)|\le L|x-y|$ for all $x,y$.
- [Uniform continuity of a function on a subset](../../../Topology/uniform-spaces/uniform-spaces-and-uniform-continuity/uniform-continuity-real.md): use the metric definition on all of $\mathbb R^d$, with a single $\delta$ for all pairs for each $\varepsilon>0$.
- [Essential supremum of a function](../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md): all errors use essential supremum norm. The pairs with either coordinate in a fixed Lebesgue null set are product-null, by $\sigma$-finiteness. Each envelope at each fixed $x$ likewise ignores arbitrary changes on that null set.

## Proof depends on

- [The inf-convolution of a lower semicontinuous function is Lipschitz](abs-to-real-g-sub-le-mul-dist.md): the same triangle inequality that bounds the ordinary inf-convolution also works for the essential infimum and supremum: changing $x$ to $x^\prime$ changes every distance penalty by at most $L|x-x^\prime|$. The envelopes are finite and bounded in absolute value by $B=\|f\|_\infty$: use the global essential bounds on $f$ and test on balls of arbitrarily small positive radius about $x$. For each $x$, the pairwise bound defining $D_L$ and the triangle inequality give $f(y)-L|x-y|\le f(z)+L|x-z|+D_L$ for almost all pairs. Hence $u_L(x)\le l_L(x)+D_L$: otherwise two positive-measure sets where the left expression is above and the right expression below a separating threshold would give a contradiction on their product.
- [Lebesgue differentiation theorem for doubling measures](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): at almost every $x$ the ball averages of $f$ tend to $f(x)$. On a ball about $x$ of radius $r$, $u_L(x)$ is at least the average of $f$ minus $Lr$, and $l_L(x)$ at most the average plus $Lr$. Therefore $l_L\le f\le u_L$ almost everywhere. Their midpoint is bounded and $L$-Lipschitz and has error at most $D_L/2$. Conversely any competitor of error $e$ satisfies $|f(y)-f(z)|\le 2e+L|y-z|$ for almost all pairs, giving the matching lower bound. For any $r>0$, $D_L\ge\omega(r)-Lr$; also $D_L\le\max(\omega(r),(2B-Lr)_+)$ by splitting at distance $r$. The bounded monotone function $\omega(r)$ has a limit at zero. Taking $r\downarrow0$ with $L$ fixed in the lower bound and then taking $L\to\infty$ with $r$ fixed in the upper bound gives $\lim_{L\to\infty}D_L=\lim_{r\downarrow0}\omega(r)$.
- [The $L^\infty$ norm of a continuous map is its supremum norm](../../../MeasureTheory/lp-spaces/essential-supremum/essential-supremum-of-continuous-maps/e-lp-norm-top-eq-enorm-continuous-map.md): bounded Lipschitz functions are uniformly dense in the bounded uniformly continuous functions. Indeed, convolve any such $g$ with the [Standard Friedrichs mollifier on Euclidean space](../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md) at scale $\delta$. The uniform error is at most $\sup_{|h|\le\delta,x}|g(x-h)-g(x)|$, tending to zero, and the derivatives are bounded by $\|g\|_\infty$ times the $L^1$ norms of the kernel derivatives. Thus the two infima of approximation errors coincide. For continuous differences the essential supremum is the supremum, first on compact balls and hence on their union (equivalently, a strict excess would hold on an open set of positive measure). If the distance is zero, a sequence of bounded uniformly continuous approximants is uniformly Cauchy and converges uniformly to a bounded uniformly continuous function equal almost everywhere to $f$. The converse follows by taking the representative itself.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=48), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §0.6, Lemma 0.39, (0.77), printed p. 36, for approximate-identity smoothing and uniform convergence on uniformly continuous data. Proving the mollifier convergence in Lemma 0.39 is posed as an exercise in Problem 0.39, printed p. 37. The two essential envelopes, the attained distance with fixed Lipschitz bound, and the limiting distance formula are deductions here.
