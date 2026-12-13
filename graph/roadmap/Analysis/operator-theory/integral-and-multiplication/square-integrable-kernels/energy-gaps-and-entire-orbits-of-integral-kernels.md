# Energy differences determine the exponential type of a conjugated integral kernel

Let $(X,\mu)$ be a $\sigma$-finite measure space with separable $L^2(X,\mu;\mathbb C)$. Let $a:X\to\mathbb R$ be measurable, not necessarily bounded. For real $t$ let $U(t)$ multiply by $e^{-ita(x)}$. Fix a nonzero square-integrable kernel $K(x,y)$, let $T_K$ be its integral operator, and set $\Delta(x,y)=a(x)-a(y)$. Given real $\alpha\le\beta$, the following conditions are equivalent:

1. $\alpha\le\Delta\le\beta$ almost everywhere for the finite measure $d\nu=|K(x,y)|^2\,d(\mu\otimes\mu)$.
2. $U(t)T_K U(-t)$ extends to an entire function $F$ with values in the Hilbert–Schmidt operators, holomorphic in their norm. Some constant $C<\infty$ satisfies both $\|F(is)\|_{\rm HS}\le C e^{\beta s}$ and $\|F(-is)\|_{\rm HS}\le C e^{-\alpha s}$ for every $s\ge0$.

Under these conditions the extension is unique. On the whole lines $t\pm is$ the same bounds hold with the optimal common prefactor $C=\|K\|_2$. The actual edges of the smallest admissible interval are recovered from the two limits

$$
 \lim_{s\to\infty}\frac{\log\|F(is)\|_{\rm HS}}s=\operatorname*{ess\,sup}_{\nu}\Delta,\qquad
 \lim_{s\to\infty}\frac{\log\|F(-is)\|_{\rm HS}}s=-\operatorname*{ess\,inf}_{\nu}\Delta.
$$

It is the energy difference on the part of $X\times X$ carrying the kernel, not the overall spread of $a$ on $X$, that sets the two rates.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $K$ is an $L^2$ class on the product; statements about its bandwidth are made up to $\nu$-null sets. In particular changing $a$ or $K$ on the corresponding null sets does not change the criterion.

## Proof depends on

- [Norm of an L² multiplication operator with measurable multiplier](../multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md): the real-time multipliers have modulus one and inverse $U(-t)$. Multiplication on the left and right of the kernel integral gives the kernel $e^{-it\Delta}K$ for real $t$. If the energy differences are confined to the stated interval, $G(z)=e^{-iz\Delta}K$ has a norm-convergent power series in product $L^2$ on every complex disk: the term of degree $j$ has norm at most $\|K\|_2(|z|\max(|\alpha|,|\beta|))^j/j!$. Its squared norm at $t+is$ is $\int e^{2s\Delta}\,d\nu$, independently of $t$. Applying the kernel isometry gives the required entire extension and the bounds for both signs; $z=0$ forces $C\ge\|K\|_2$.
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): write $J:K\mapsto T_K$ for the linear isometry into Hilbert–Schmidt operators. Its range is closed by completeness. Any entire extension must lie in this range: after quotienting by it and applying any continuous complex-linear functional, one gets a scalar entire function vanishing on the real axis. The [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md), applied on the plane with zeros accumulating at zero, makes that scalar function identically zero. By [Topological coannihilator of the whole dual](../../../banach-spaces/duality-and-weak-topologies/annihilators-and-the-bipolar-theorem/topological-coannihilator-top.md), the quotient-valued function is zero as well. The same argument gives uniqueness. Write $G=J^{-1}F$ on that range. For an integer $N\ge1$, multiply kernels by $\mathbf1_{|\Delta|\le N}$, a contraction $P_N$. The entire functions $P_NG(z)$ and $e^{-iz\Delta}P_NK$ agree on the real axis; the second is entire by the bounded-band series, so scalar testing again gives equality everywhere. If $\nu(\Delta>\beta)>0$, some $\epsilon>0$ and finite $N$ give a set $E=\{|\Delta|\le N,\ \Delta\ge\beta+\epsilon\}$ of positive $\nu$-mass. At $z=is$, $\|F(is)\|_{\rm HS}\ge\|P_NG(is)\|_2\ge\sqrt{\nu(E)}\,e^{s(\beta+\epsilon)}$, contrary to the first assumed bound. At $z=-is$ the same argument with $\Delta\le\alpha-\epsilon$ gives the other support bound. Finally let $b_*$ be the essential supremum of $\Delta$. The integral norm formula gives an upper rate $b_*$ and the sets $\{\Delta>b_*-\epsilon\}$ have positive mass for every $\epsilon>0$, giving lower rate at least $b_*-\epsilon$. Sending $\epsilon$ to zero proves the first limit, and applying the argument to $-\Delta$ proves the second. No complex-time multiplication operators $U(z)$ on all of $L^2(X)$ are needed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.3, (6.11), printed p. 163, and Lemma 6.10, (6.16), printed p. 164, for the integral-operator convention and equality of the squared kernel and Hilbert–Schmidt norms. The energy-difference support criterion, converse by truncation and sharp one-sided growth rates are deductions here.
