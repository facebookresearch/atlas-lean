# When a chirped Gaussian attains minimum Fourier uncertainty

Let $a>0$, $b\in\mathbb R$, and take the unit vector

$$
\psi_0(x)=(a/\pi)^{1/4}\exp[-(a+ib)x^2/2]
$$

on the real line. Evolve it by the free group $\psi_t=e^{it\partial_x^2}\psi_0$. Write $V_x(t)$ for the variance of the spatial density $|\psi_t(x)|^2$ and $V_p(t)$ for the variance of the unitary angular-frequency Fourier density $|\widehat\psi_t(p)|^2$. Put $c=a^2+b^2$. Then

$$
 V_x(t)=\frac{(1-2bt)^2+4a^2t^2}{2a},\qquad V_p(t)=\frac{c}{2a}.
$$

There is exactly one time $t_*=b/(2c)$ at which the Fourier uncertainty product takes its minimum value $1/2$. It is also the unique time of minimum position variance, $V_x(t_*)=a/(2c)$. In fact

$$
 V_x(t)V_p(t)=\tfrac14+\frac{c^2}{a^2}(t-t_*)^2.
$$

With the phase sign in the initial datum above, positive $b$ means that the packet first narrows in forward time; for negative $b$ its narrowest point is in the past.

## Depends on

- [Heisenberg's uncertainty principle about the mean position](heisenberg-uncertainty-centered.md): the uncertainty product is $\sqrt{V_x(t)V_p(t)}$. Here both means are zero by evenness. With angular frequency, the Fourier transform of the derivative is $ip\widehat\psi_t(p)$, so the centered inequality has lower bound $1/2$ for this normalized packet.

## Proof depends on

- [Quadratic-phase formula for free evolution](../../../operator-theory/integral-and-multiplication/free-laplacian/quadratic-phase-formula-for-free-evolution.md): in angular frequency the evolution multiplies by $e^{-itp^2}$, preserving the frequency density at each $p$.
- [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md): put $z=a+ib$. After conversion to the unitary angular-frequency convention, the transform of $e^{-zx^2/2}$ is $z^{-1/2}e^{-p^2/(2z)}$. Thus the frequency density is proportional to $\exp[-(a/c)p^2]$. Inverting after multiplication by the free phase gives a Gaussian in position whose quadratic coefficient is $z_t=(1/z+2it)^{-1}=z/(1+2itz)$. The inverse Gaussian integral is valid since $\operatorname{Re}(1/z+2it)=a/c>0$. Its position density is proportional to $e^{-\operatorname{Re}(z_t)x^2}$, with $\operatorname{Re}(z_t)=a/[(1-2bt)^2+4a^2t^2]$.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): the Gaussian integral shows that $\|\psi_0\|_2=1$. For a normalized density proportional to $e^{-hx^2}$ with $h>0$, integrating $(xe^{-hx^2})^\prime$ over the line gives variance $1/(2h)$. Applying this to both densities yields the first two formulas. Since $(1-2bt)^2+4a^2t^2=4c(t-b/(2c))^2+a^2/c$, the displayed product follows. Its quadratic coefficient is positive, which also proves uniqueness of the minimizing time.

## Related topics

- [Minimum uncertainty and free spreading of a Gaussian packet](../../../../Physics/quantum-theory-and-statistics/uncertainty-and-exchange/minimum-uncertainty-and-free-gaussian-spreading.md): treats the initially unchirped packet, with the time origin at minimum width.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=200), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, Lemma 7.3, (7.8), printed pp. 188–189, for the transform of a Gaussian with complex quadratic coefficient; §7.4, (7.38), printed p. 199, for the free evolution multiplier. In §8.1, (8.12)–(8.13), printed p. 209, the unchirped Gaussian attains the Heisenberg bound; verifying that equality is posed as an exercise in Problem 8.1, printed p. 209. The time of focus and the uncertainty formula for a chirped input are deductions here, not claims of that exercise.
