# Diffusivity and reaction from two traveling fronts

In the scalar equation on the line

$$u_t=(D(u)u_x)_x+f(u),$$

both the strictly positive diffusivity $D$ and the real reaction $f$ are unknown smooth functions of the **level** on $[0,1]$. No sign condition is imposed on $f$ in the interior. Observe two decreasing fronts $U_i(x-c_it)$, with distinct known positive speeds $0<c_1<c_2$. Each $U_i$ is smooth on the whole line, takes values in $(0,1)$, has strictly negative derivative, and tends to $1$ on the left and $0$ on the right. The spatial length scale is calibrated; each profile can have an arbitrary translation. Assume the following front class explicitly: writing $s$ for the level, the positive slope magnitude satisfies

$$p_i(s)=-U_i'(U_i^{-1}(s))=s(1-s)h_i(s),\qquad h_i\in C^\infty[0,1],\quad h_i>0\text{ on }[0,1].$$

Thus the zeros of the slopes at the two endstates are simple. The result is not a claim about algebraic tails, degenerate diffusion, or identifiability outside the observed level interval.

**Range and reconstruction.** Require $h_1>h_2$ on the entire closed interval: at a fixed level the *slower* front has strictly larger slope magnitude, including the one-sided tail rates after normalization. Define

$$H=(h_1^2-h_2^2)^{1/2},\qquad I=(c_1h_1-c_2h_2)/H,\qquad J(s)=\int_0^s I(v)\,dv.$$

The remaining necessary and sufficient tests are

$$J(1)=0,\qquad J(s)>0\quad(0<s<1),\qquad I(0)>0>I(1).$$

For data in the range there is exactly one pair $(D,f)$ on $[0,1]$. In the interior it is

$$D(s)=\frac{J(s)}{s(1-s)H(s)},\qquad f(s)=c_i p_i(s)-p_i(s)(D p_i)'(s)\quad(i=1,2).$$

The formulas extend smoothly to the ends. In particular, writing $a_i=h_i(0)$ and $b_i=h_i(1)$,

$$D(0)=\frac{c_1a_1-c_2a_2}{a_1^2-a_2^2},\quad D(1)=\frac{c_2b_2-c_1b_1}{b_1^2-b_2^2},\quad f(0)=f(1)=0,$$

$$f'(0)=c_i a_i-D(0)a_i^2,\qquad f'(1)=-c_i b_i-D(1)b_i^2.$$

**Without clocks.** If only the two shapes are known, still assuming distinct positive speeds, the steeper shape must be the slower one. Their ratio is forced:

$$\frac{c_2}{c_1}=\frac{\int_0^1 h_1/H}{\int_0^1 h_2/H}.$$

After ordering, use $c_1=1$ and this ratio to run the range test above. For compatible shapes all possibilities are obtained by multiplying both speeds, $D$ and $f$ by the same positive number. One shape, even at a known speed, generally determines neither constitutive law.

## Depends on

- [Traveling front of the Fisher–KPP equation](../../is-front.md): as in the endstate convention for a Fisher–KPP front, the spatial variable runs from the state $1$ down to $0$. Here the constitutive laws need not be constant diffusivity and logistic reaction. A measured shape determines $p_i$ independent of its translation. Conversely any such positive $h_i$ determines the shape up to translation: invert $\xi(s)=-\int_{1/2}^s[p_i(v)]^{-1}\,dv$. This strictly decreasing map covers the whole real line, since $1/p_i$ has nonintegrable simple poles at both ends. Its inverse has $U_i'=-p_i(U_i)$.

## Proof depends on

- [Product rule for the diffusion term](deriv-mul-deriv.md): keeping the derivative of the diffusivity in the divergence term, substitution of $U(x-ct)$ gives $c p=p(Dp)'+f$ at every interior level; primes on $p,D$ denote level derivatives. Indeed $D(U)U'=-Dp$ and $d/d\xi=-p\,d/ds$. Thus each front fixes one expression for $f$. Subtracting the expressions gives

$$ W D'+\tfrac12 W'D=c_1p_1-c_2p_2,\qquad W=p_1^2-p_2^2.$$

**Why the slopes cannot cross.** On any component of $W<0$ one has $(D\sqrt{-W})'=(c_2p_2-c_1p_1)/\sqrt{-W}>0$. At the component's right end $D\sqrt{-W}$ tends to zero, whether the endpoint is interior or $s=1$, because $D$ is bounded and both slopes vanish at $1$. This contradicts strict increase of a positive quantity. Thus $W\ge0$. At a hypothetical interior zero $p_1=p_2=p>0$, the displayed identity gives $W'=2(c_1-c_2)p/D<0$, inconsistent with an interior minimum. Hence $p_1>p_2$ in the interior. The normalized slopes satisfy $a_1\ge a_2$ and $b_1\ge b_2$ by continuity. From either expression for $f$ expand $p_i=a_i s+O(s^2)$ on the left, $p_i=b_i(1-s)+O((1-s)^2)$ on the right. These expansions give exactly the two $f'$ identities in the statement, without dividing by $a_1-a_2$ or $b_1-b_2$. If the tail slopes were equal at an end, subtracting the corresponding identities would give $(c_1-c_2)a_1=0$ or $(c_1-c_2)b_1=0$, impossible. This proves strict ordering up to both ends.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): since $W>0$ inside, divide the difference equation by $\sqrt W=s(1-s)H$ to obtain $(D\sqrt W)'=I$. The left endpoint limit is zero, so integration gives $J=D\sqrt W$. The right endpoint limit forces $J(1)=0$, and positivity gives $J>0$ inside. Differentiating $D s(1-s)H$ at the endpoints gives $I(0)=D(0)H(0)>0$ and $I(1)=-D(1)H(1)<0$. Dividing by $H$ yields the endpoint diffusivities stated above. Conversely, for smooth profiles passing the tests, $H$ and $I$ are smooth with $H>0$. Near zero, $J(s)/s=\int_0^1 I(ts)\,dt$; near one, $J(s)/(1-s)=-\int_0^1 I(1-t(1-s))\,dt$. Thus $D$ is smooth on the closed interval and the endpoint signs make it strictly positive there. Differentiating $D\sqrt W=J$ proves that the two proposed expressions for $f$ agree. Each is smooth on $[0,1]$. Inverting the two slope quadratures produces actual fronts of the measured shapes, and substitution verifies the PDE. This proves sufficiency as well as uniqueness. The unclocked ratio is just $J(1)=0$ solved for $c_2/c_1$; its denominator is strictly positive. The strict ordering gives a ratio greater than one. The other three sign tests are unchanged under common positive rescaling, and the recovered formulas are homogeneous of degree one in the speeds, proving the unclocked assertion.

**Stability at the endstates as well as in the interior.** On exact compatible data with $\|h_i\|_{C^1},|c_i|\le M$ and $h_1^2-h_2^2\ge\delta>0$, the map to $(D,f)$ in the uniform norms is Lipschitz in $\sum_i(\|h_i-\tilde h_i\|_{C^1}+|c_i-\tilde c_i|)$, with a constant depending only on $M,\delta$ when both datasets obey the bounds. Indeed subtraction of squares, division by $H+\tilde H\ge2\sqrt\delta$, and $H'=(h_1h_1'-h_2h_2')/H$ bound differences of $H$, $1/H$ and $h_i/H$ in $C^1$ by that error times such a constant. Hence $I$ is uniformly Lipschitz in the data in the sup norm, as is $J$ in $C^1$. For two exact sets $\Delta J$ vanishes at both ends, so $|\Delta J(s)|\le\min(s,1-s)\|\Delta I\|_\infty$. The quotient $\Delta J/[s(1-s)]$ is uniformly bounded by $2\|\Delta I\|_\infty$, with the same bound at the ends by continuity. Applying this bound also to each $J$ gives the Lipschitz estimate for $D$. For the reaction use $Dp_i=J h_i/H$ before differentiating: its derivative is $I h_i/H+J(h_i/H)'$, uniformly bounded and Lipschitz in the indicated data. This proves the claimed bound without requiring control of a second derivative of $h_i$. It does not assert stability in the uniform norm of the raw spatial front images, nor compatibility of arbitrary noisy inputs.

**Actual examples.** With one supplied shape $p=s(1-s)h$ and its speed $c>0$, every smooth positive $D$ gives a realization by $f=cp-p(Dp)'$. Taking a nonzero smooth bump supported in $(0,1)$ and adding a small multiple to $D$ preserves positivity and changes $f$: a compactly supported nonzero multiple of $p$ cannot have identically zero derivative. Both models have the same front at the same speed and can even agree near both endstates.

For an explicit two-front family take $v>0$, $h_1(s)=\cosh(v+s)$, $h_2(s)=\sinh(v+s)$, $c_1=1$ and $c_2=\coth(v+1/2)$. Here $H=1$ and

$$I(s)=\frac{\sinh(1/2-s)}{\sinh(v+1/2)},\qquad J(s)=\frac{\cosh(1/2)-\cosh(1/2-s)}{\sinh(v+1/2)}.$$

The sign and endpoint conditions all hold, so the two slope quadratures give distinct genuine waves of the same smooth equation with the stated unequal speeds. In contrast if $h_1/h_2$ is a constant greater than one, the only possible speed ratio equals that constant and $I$ then vanishes identically: no such pair is realizable by positive $D$. Ordering and the speed-ratio sum rule alone are not sufficient.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.4, (1.4.8), printed p. 18, for the source-free divergence-form diffusion balance; §2.1.B, (2.1.B.8), printed p. 36, and the KdV calculation following (2.1.B.9), printed pp. 36–37, for the traveling coordinate and use of slope as a function of profile level. The reaction and level-dependent diffusion are assumptions of the present model. The two-front range, inverse and relative speed, slope ordering, stability and examples are deductions here.
