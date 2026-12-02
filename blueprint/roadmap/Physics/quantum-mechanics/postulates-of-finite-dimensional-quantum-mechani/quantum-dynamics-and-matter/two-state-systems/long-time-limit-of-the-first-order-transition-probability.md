# Long-time limit of the first-order transition probability

The first-order transition probability under a harmonic perturbation is a squared-sinc function of the detuning whose area grows linearly in time; averaged against an integrable spectral weight continuous at resonance, it grows like $2\pi t$ times the weight there, which is the constant rate of Fermi's golden rule.

**Theorem.** For $t>0$ and $x\in\mathbb R$ let

$$
F_t(x)=\Big|\int_0^t e^{ixs}\,ds\Big|^2,\qquad\text{so}\qquad F_t(x)=\frac{\sin^2(xt/2)}{(x/2)^2}\ \ (x\ne0),\quad F_t(0)=t^2 .
$$

1. For every $t>0$, $\int_{\mathbb R}F_t(x)\,dx=2\pi t$.
2. If $g\in L^1(\mathbb R)$ and $g$ is continuous at $\omega_0\in\mathbb R$, then

$$
\lim_{t\to\infty}\frac1t\int_{\mathbb R}g(\omega)\,F_t(\omega-\omega_0)\,d\omega=2\pi\,g(\omega_0).
$$

In first-order time-dependent perturbation theory, a constant coupling $V$ between two levels of Bohr frequency $\omega_0$, switched on at time $0$ with time dependence $e^{-i\omega s}$, gives the transition amplitude $-(i/\hbar)V\int_0^te^{i(\omega_0-\omega)s}\,ds$ and so the probability $|V|^2F_t(\omega-\omega_0)/\hbar^2$; the small-coupling expansion of the [Rabi formula](rabi-formula-for-a-rotating-two-level-drive.md), $|\Omega|^2\sin^2(\Delta t/2)/\Delta^2=\tfrac14|\Omega|^2F_t(\Delta)$, agrees with it. Feynman's absorption of light with a spread of frequencies, weighted by its intensity per unit frequency, then gives a probability proportional to $t$. The theorem is the mathematical step; the validity of the first-order approximation is a separate physical assumption.

## Depends on

None.

## Proof depends on

None.

## Expansion

For part 1, substitute $u=xt/2$: $\int F_t=2t\int_{\mathbb R}\sin^2u/u^2\,du=2\pi t$, using $\int_{\mathbb R}\sin^2u/u^2\,du=\pi$. For part 2 write $F_t(x)/t=tK(tx)$ with $K(y)=\sin^2(y/2)/(y/2)^2$, so $K\ge0$, $\int K=2\pi$ and $K(y)\le\min(1,4/y^2)$. Given $\varepsilon>0$ choose $\delta>0$ with $|g(\omega)-g(\omega_0)|<\varepsilon$ for $|\omega-\omega_0|<\delta$. The part of $\frac1t\int(g(\omega)-g(\omega_0))F_t(\omega-\omega_0)\,d\omega$ over $|\omega-\omega_0|<\delta$ is at most $2\pi\varepsilon$; on $|\omega-\omega_0|\ge\delta$ the kernel is at most $4/(t\delta^2)$, so that part is at most $4\|g\|_1/(t\delta^2)$, and the integral of $g(\omega_0)tK(t(\omega-\omega_0))$ over that set is at most $|g(\omega_0)|\int_{|y|\ge t\delta}K$, both tending to $0$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 9-5 and 9-6 ([official online edition](https://www.feynmanlectures.caltech.edu/III_09.html#Ch9-S6)); the source integrates the off-resonance transition probability over the frequency spread of incoherent light and finds a probability proportional to the time.
