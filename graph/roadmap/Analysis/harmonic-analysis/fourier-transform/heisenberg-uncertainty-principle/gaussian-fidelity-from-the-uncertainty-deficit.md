# Gaussian overlap from the covariance-adjusted uncertainty deficit

Let $f$ be a locally absolutely continuous complex function on $\mathbb R$ with $\|f\|_2=1$ and $f',xf\in L^2$. Put $m=\int x|f|^2\,dx$, $p=\int\operatorname{Im}(\bar f f')\,dx$, and $y=x-m$. Define the position variance, momentum variance and covariance by

$$
 V=\int y^2|f|^2\,dx,\qquad W=\int|f'-ipf|^2\,dx,\qquad C=\int y\operatorname{Im}(\bar f f')\,dx.
$$

Then $V>0$. The normalized Gaussian with the matching center, mean momentum, position variance and quadratic phase is

$$
 G(x)=(2\pi V)^{-1/4}\exp\!\left(-\frac{y^2}{4V}+ipy+i\frac{C}{2V}y^2\right).
$$

Its squared overlap with $f$ satisfies

$$
 1-|\langle G,f\rangle|^2\ \le\ VW-C^2-\tfrac14.
$$

Thus a small covariance-adjusted uncertainty deficit forces $f$ close to this particular Gaussian line: the left side is the squared distance to $\mathbb CG$. The deficit vanishes exactly when $f=e^{i\theta}G$ for some real $\theta$. No second derivative of $f$ is required.

## Depends on

- [Heisenberg's uncertainty principle about the mean position](heisenberg-uncertainty-centered.md): $y=x-m$ centers the position measurement; the momentum convention is $-i\,d/dx$. Cauchy–Schwarz makes all moments in the statement finite, and $V=0$ would force $f$ to vanish almost everywhere off the singleton $\{m\}$, contrary to normalization. The Gaussian integral gives $\|G\|_2=1$, with $|G|^2$ the normal density of mean $m$ and variance $V$.

## Proof depends on

- [Integration-by-parts identity for Heisenberg's inequality](schwartz-integral-sq-eq-neg-two-mul.md): for this larger domain the integration-by-parts identity reads $\operatorname{Re}\int y\bar f f^\prime=-1/2$. Indeed use cutoffs $\chi_R(y)=\chi(y/R)$ with $0\le\chi\le1$, equal to one on $[-1,1]$ and zero outside $[-2,2]$. Integrate the derivative of $\chi_R y|f|^2$; the term $y\chi_R^\prime|f|^2$ has integral tending to zero by its uniform bound by a constant times the $L^2$ tail. The other terms converge by $y f,f^\prime\in L^2$. Put $v=e^{-ipy-iCy^2/(2V)}f$. Its position variance is $V$; expanding $v^\prime$ gives $\|v^\prime\|_2^2=W-C^2/V$, since the centered current paired with $y$ integrates to $C$. The same real integration-by-parts identity applies to $v$. Therefore $V\|v^\prime+yv/(2V)\|_2^2=VW-C^2-1/4$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): write $g=|G|$, $w=g^2$ and $h=v/g$, a locally absolutely continuous function. Then $g h^\prime=v^\prime+yv/(2V)$. The squared distance of $v$ to $\mathbb Cg$ is the minimum over constants $a$ of $\int|h-a|^2w$, so it is at most the value at $a=h(m)$. For $x\ge m$, $|h(x)-h(m)|^2\le(x-m)\int_m^x |h^\prime(t)|^2\,dt$. Multiply by $w(x)$ and interchange the nonnegative integrals. For $t\ge m$, $\int_t^\infty(x-m)w(x)\,dx=Vw(t)$ since $Vw^\prime=-(x-m)w$. Reflection about $m$ gives the corresponding estimate on the other half-line. Adding yields $\int|h-h(m)|^2w\le V\int|h^\prime|^2w$, exactly the deficit bound after restoring the phase. If the deficit vanishes then $h^\prime=0$ almost everywhere, so $h$ is constant. Normalization forces that constant to have modulus one. Conversely such a multiple has $h^\prime=0$, hence zero deficit. In particular for an unchirped Gaussian $C=0$ and $VW=1/4$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=205), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, Theorem 7.11 and (7.18), printed p. 193, for the centered position–momentum product bound on Schwartz functions and its integration-by-parts proof. Checking that the unchirped Gaussian (8.13) attains the minimum is posed as an exercise in Problem 8.1, printed p. 209. The matched quadratic phase, exact squared residual and quantitative overlap bound on the first-derivative domain are deductions here.
