# Convex flux laws from entropy loss at two shock strengths

In the scalar law $u_t+F(u)_x=0$ on the line take a flux

$$F(v)=\gamma v^2/2+\alpha v+\beta+f(v),\qquad \gamma>0\text{ known},\quad f\in\mathcal S(\mathbb R)\text{ real},\quad \gamma+f''>0.$$

Here $\mathcal S$ is the Schwartz class. For every labeled state midpoint $m\in\mathbb R$ produce the decreasing shock from $m+r$ to $m-r$, where the half-strength $r>0$ is fixed. For the quadratic entropy $\eta(v)=v^2/2$ and its flux $q'(v)=vF'(v)$, observe $D_r(m)$, the **negative** coefficient of $\delta(x-st)$ in $\partial_t\eta(u)+\partial_xq(u)$. The Dirac mass here is integrated against $dt$ along the front, not geometric arclength. No speed $s$, spatial profile, or flux value is observed. Define the background-subtracted, normalized data $H_r=(D_r-2\gamma r^3/3)/(2r)$.

Two strength profiles $H_r,H_{2r}$ determine the perturbation $f$ by the explicit multiplier inverse and range test below. The affine part of $F$ is entirely invisible. The stable norm of $f$ has Fourier weight $w(r\xi)=\min(1,|r\xi|^2)$: there are absolute constants $0<c<C$ such that

$$ c\|w(r\xi)\widehat f(\xi)\|_2\le (\|H_r\|_2^2+\|H_{2r}\|_2^2)^{1/2}\le C\|w(r\xi)\widehat f(\xi)\|_2.$$

Use the unitary Fourier transform with angular frequency $\xi$. The same bounds hold for differences, and the quadratic order of vanishing at low frequency is sharp. One strength already gives exact uniqueness in this class but has no uniform lower bound at high frequency. For general half-strengths $r,\lambda r$ with fixed $\lambda>0$, a uniform **high-frequency** lower bound holds exactly when $\lambda$ is rational with reduced numerator and denominator of opposite parity. This last assertion concerns sufficiently large $|r\xi|$, not potential finite-frequency zeros of an arbitrary pair.

## Depends on

- [Integral weak solution of a scalar conservation law](weak-solution-of-scalar-conservation-law.md): each experiment is a weak solution with constant states separated by a straight front, for a one-dimensional flux. The variable $m$ in the data and in the Fourier transform is a state midpoint, not the spatial coordinate $x$.

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md): write $h=m+r$, $l=m-r$. The speed is $s=(F(h)-F(l))/(2r)$. Distributional differentiation of the step gives $D_r=q(h)-q(l)-s(\eta(h)-\eta(l))$. Integrating $vF'(v)$ by parts and using $\eta(h)-\eta(l)=2rm$ yields

$$D_r(m)=r[F(m+r)+F(m-r)]-\int_{m-r}^{m+r} F(v)\,dv.$$

Thus the entropy loss measures the trapezoid error on a sliding interval of states. Every affine flux term cancels and the quadratic background contributes $2\gamma r^3/3$. The two translates of $f$ give a cosine multiplier and the box average gives a sinc multiplier. Put $A(z)=\cos z-\sin z/z$ for $z\ne0$ and $A(0)=0$. In angular-frequency convention $\widehat H_r(\xi)=A(r\xi)\widehat f(\xi)$.

For dyadic strengths put $z=r\xi$, $A_1=A(z)$, $A_2=A(2z)$ and $S=A_1^2+A_2^2$. There is no common zero except zero: if $z\ne0$ and $\sin z=z\cos z$, then $A(2z)=\cos^2 z-\sin^2 z-\sin z\cos z/z=-\sin^2 z\ne0$. Near zero $A(z)=-z^2/3+O(z^4)$, so $\sqrt S/|z|^2\to\sqrt{17}/3$. At infinity the two multipliers differ from $\cos z,\cos(2z)$ by $O(1/|z|)$. These two cosines cannot both have modulus below $1/2$, since $\cos(2z)=2\cos^2 z-1$. Compactness on intervening annuli then proves $c w(z)\le\sqrt S\le C w(z)$, and the [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md) gives the stated estimates. In terms of the linked cycles-per-unit transform $\mathcal F$, our angular convention is $\widehat f(\xi)=(2\pi)^{-1/2}\mathcal F f(\xi/(2\pi))$, so the $L^2$ norm is unchanged.

For an exact range test require both real normalized data profiles to be Schwartz. Denote their transforms by $Y_1,Y_2$. For $\xi\ne0$ require $A_1Y_2=A_2Y_1$, and form

$$G(\xi)=\frac{A_1Y_1+A_2Y_2}{S}.$$

Require $G$ to extend to a Schwartz function on the line, with inverse transform $f$ real and $\gamma+f''>0$. These are necessary for admissible records. Conversely the consistency equation makes the vector $(Y_1,Y_2)$ equal to $(A_1G,A_2G)$ off zero, and continuity gives equality at zero. Fourier inversion then proves sufficiency, including the fixed background. The continuous extension at zero is unique: an arbitrary extra constant or linear term in the flux belongs to the separate affine freedom, not to the Schwartz perturbation. For a single strength $A$ is nonzero real analytic except at isolated zeros (with the removable value at zero); exact knowledge of its product with a continuous transform determines the latter on a dense set and hence everywhere.
- [Lax entropy condition for scalar conservation laws](lax-entropy-condition-for-scalar-shocks.md): strict convexity makes every decreasing step used above a compressive admissible shock. It also allows the following stability obstructions to be realized **within** the stated flux class, not just by formal multipliers.

For two half-strengths the high-frequency question reduces to whether $\cos z$ and $\cos(\lambda z)$ can both tend to zero along $z\to\infty$: the sinc corrections tend to zero. If $\lambda=P/Q$ in coprime positive integers, the cosine pair is periodic with period $2\pi Q$. Simultaneous zeros require $P(2k+1)=Q(2j+1)$ for integers $j,k$, which is possible precisely when both $P,Q$ are odd (take $2k+1=Q$, $2j+1=P$). If their parities differ, the squared cosine sum has a positive minimum over one period, so the multiplier pair is bounded below for all sufficiently large frequencies. If both are odd, simultaneous cosine zeros repeat at arbitrarily large positive $z$, and both multipliers tend to zero there. For irrational $\lambda$, along $z_k=(k+1/2)\pi$ the phase $\lambda(k+1/2)$ modulo one visits every interval arbitrarily far along the sequence: for each $N$ the pigeonhole principle gives $1\le h\le N$ with $0<\eta=\operatorname{dist}(h\lambda,\mathbb Z)\le1/N$. Starting at any index and advancing in steps of $h$, the first $1+\lfloor1/\eta\rfloor$ phases have circular gaps at most $\eta$, since successive phases differ by $\pm\eta$ modulo one. Taking arbitrarily large starting indices and $N$ proves the assertion; hence a subsequence approaches $1/2$ modulo one. This makes both multipliers small. One strength alone also tends to zero along these cosine zeros. This proves the asserted parity classification and the one-strength obstruction at the symbol level.

For any failing case take a sequence of positive frequencies tending to infinity where all measured multipliers tend to zero. By continuity choose increasingly narrow neighborhoods there and at their negatives on which all are uniformly small. Choose a nonzero real even smooth Fourier bump supported in each such symmetric pair of intervals; its inverse transform $v$ is real Schwartz. Relative to $\|v\|_2$, the measured norms tend to zero by Plancherel. The two fluxes $\gamma u^2/2$ and $\gamma u^2/2+\varepsilon v(u)$ are both strictly convex by choosing $\varepsilon>0$ separately for each bump with $\varepsilon\|v''\|_\infty<\gamma$. This scaling does not alter the ratio, so no high-frequency lower bound for differences survives even among admissible experiments. Likewise, to see low-frequency sharpness for the dyadic pair, localize these bumps to $\delta<|r\xi|<2\delta$, $\delta\downarrow0$. The data-to-perturbation norm ratio is comparable to $\delta^2$. No lower bound can replace the quadratic low-frequency weight by $|r\xi|^a$ with $a<2$, nor can an upper bound replace it with a power $a>2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=361), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.6)–(12.1.8), printed pp. 351–352, for the conservation law and straight-jump speed; (12.1.10)–(12.1.13), printed pp. 353–354, for the quadratic entropy, jump defect and inequality. The sign of the jump coefficient is posed as an exercise in Exercise 12.1.1, printed p. 353. The sliding trapezoid multiplier, inverse and range test, stability weights and parity classification are deductions here.
