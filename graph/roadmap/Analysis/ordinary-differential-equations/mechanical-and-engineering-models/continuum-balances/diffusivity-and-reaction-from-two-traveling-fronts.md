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

For data in the range there is exactly one pair $(D,f)$ on $[0,1]$. In the interior it is, with primes on functions of the level denoting derivatives in $s$,

$$D(s)=\frac{J(s)}{s(1-s)H(s)},\qquad f(s)=c_i p_i(s)-p_i(s)(D p_i)'(s)\quad(i=1,2).$$

The formulas extend smoothly to the ends. In particular, writing $a_i=h_i(0)$ and $b_i=h_i(1)$,

$$D(0)=\frac{c_1a_1-c_2a_2}{a_1^2-a_2^2},\quad D(1)=\frac{c_2b_2-c_1b_1}{b_1^2-b_2^2},\quad f(0)=f(1)=0,$$

$$f'(0)=c_i a_i-D(0)a_i^2,\qquad f'(1)=-c_i b_i-D(1)b_i^2.$$

**Without clocks.** If only the two shapes are known, still assuming distinct positive speeds, the steeper shape must be the slower one. Their ratio is forced:

$$\frac{c_2}{c_1}=\frac{\int_0^1 h_1/H}{\int_0^1 h_2/H}.$$

After ordering, use $c_1=1$ and this ratio to run the range test above. For compatible shapes all possibilities are obtained by multiplying both speeds, $D$ and $f$ by the same positive number. One shape, even at a known speed, generally determines neither constitutive law.

## Depends on

- [Traveling front of the Fisher–KPP equation](../../is-front.md)

## Proof depends on

- [Product rule for the diffusion term](deriv-mul-deriv.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.4, (1.4.8), printed p. 18, for the source-free divergence-form diffusion balance; §2.1.B, (2.1.B.8), printed p. 36, and the KdV calculation following (2.1.B.9), printed pp. 36–37, for the traveling coordinate and use of slope as a function of profile level. The reaction and level-dependent diffusion are assumptions of the present model. The main result is derived here.
