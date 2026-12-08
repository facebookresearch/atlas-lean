# Liouville's theorem for Hamiltonian flows

Let $U$ be open in $\mathbb R^{2n}$ with coordinates $(p_1,\ldots,p_n,q_1,\ldots,q_n)$, $I$ a nonempty open interval, and $H$ jointly $C^2$ on $U\times I$. At fixed time put $X_H=(-\partial_q H,\partial_p H)$, so $\dot p_i=-\partial_{q_i}H$ and $\dot q_i=\partial_{p_i}H$. For every $t\in I$ and $x\in U$, the divergence, the trace of the spatial derivative of $X_H$, is $\sum_i (\partial_{q_i}\partial_{p_i}H-\partial_{p_i}\partial_{q_i}H)=0$.

Fix $s\in I$. For each $t\in I$ let $\Phi_t:S_t\to T_t$ be a homeomorphism of open sets, with $S_t\subseteq S_s\subseteq U$, $T_t\subseteq U$, and $\Phi_s(x)=x$ on $S_s$. Suppose $\{(x,t):t\in I,\ x\in S_t\}$ is open and $(x,t)\mapsto\Phi_t(x)$ is jointly $C^1$ there. For each $x\in S_s$ assume its time set $\{t\in I:x\in S_t\}$ is an interval containing $s$, on which $\frac{d}{dt}\Phi_t(x)=X_H(\Phi_t(x),t)$. Then $\det D\Phi_t(x)=1$ for every $x\in S_t$ and $t\in I$, and $\lambda(\Phi_t(D))=\lambda(D)$ for every Borel $D\subseteq S_t$, where $\lambda$ is Lebesgue measure.

Let $\rho_s$ be nonnegative and integrable on $U$. For each $t\in I$, if $\rho_t=\rho_s\circ\Phi_t^{-1}$ on $T_t$, then $\int_{\Phi_t(D)}\rho_t\,d\lambda=\int_D\rho_s\,d\lambda$ for every Borel $D\subseteq S_t$. If $\rho(y,t)$ is jointly $C^1$ on $\{(y,t):t\in I,\ y\in T_t\}$ and equals $\rho_s(\Phi_t^{-1}(y))$ for every such pair, then on that set

$$
\partial_t\rho=\sum_i(\partial_{p_i}\rho\,\partial_{q_i}H-\partial_{q_i}\rho\,\partial_{p_i}H).
$$

The right-hand side is the [standard Poisson bracket](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md) of $\rho$ and $H$ in this coordinate convention.

## Sources

- D. Tong, *Classical Dynamics*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf), University of Cambridge, §4.2, Eqs. (4.42)–(4.50) (the phase-space volume is preserved), §4.2.1, Eqs. (4.53)–(4.54) (Liouville's equation; the theorem holds whether or not $\partial H/\partial t = 0$), and §4.3, Eq. (4.60) (the bracket convention).
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989, Chapter 3, §16 (Liouville's theorem). [doi:10.1007/978-1-4757-2063-1](https://doi.org/10.1007/978-1-4757-2063-1)
- L. Susskind and G. Hrabovsky, *The Theoretical Minimum: What You Need to Know to Start Doing Physics*, Basic Books, New York, 2013, ISBN 978-0-465-02811-5, Lecture 9 (the phase-space fluid and the Gibbs–Liouville theorem) and Lecture 10 (Poisson brackets). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, Classical Mechanics (Fall 2011), lecture 7, "Liouville's theorem". [lecture page](https://theoreticalminimum.com/courses/classical-mechanics/2011/fall/lecture-7)
