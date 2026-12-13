# One period of interval Schrödinger intensity determines the initial state up to phase

Let $L,\kappa>0$. For $f\in L^2(0,L;\mathbb C)$ let $u$ be its Dirichlet evolution for $u_t=i\kappa u_{xx}$. Put $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $c_n=\int_0^L f(x)e_n(x)\,dx$, $\omega=\kappa\pi^2/L^2$, and $T=2\pi/\omega$. The intensity $\rho(t,x)=|u(t,x)|^2$, known almost everywhere on $(0,T)\times(0,L)$, determines $f$ up to a constant complex scalar of modulus one. Explicitly, for integers $d\ge0$, $k\ge1$, measure

$$
 A(d,k)=\frac{2}{T}\int_0^T\int_0^L \rho(t,x)e^{i\omega dt}\cos(k\pi x/L)\,dx\,dt.
$$

Then for $m>n\ge1$ and $j\ge1$,

$$
 c_m\overline{c_n}=A(m^2-n^2,m-n),\qquad |c_j|^2=-A(0,2j).
$$

In contrast, the time-averaged spatial density alone determines exactly the populations $|c_j|^2$: arbitrary independent changes of the phases of the coefficients preserve that average.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md): intensity measurements are invariant under a single constant phase. The claimed uniqueness concerns the full position- and time-resolved data on the displayed domain, not an individual time snapshot.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescaling the real sine basis on the unit interval and expanding the real and imaginary parts gives the displayed complex orthonormal basis. In it the forward solution is $u(t)=\sum_{j\ge1}c_j e^{-i\omega j^2t}e_j$. Truncate at $N$ to obtain $u_N$. The tail has squared spatial norm $\sum_{j>N}|c_j|^2$ at every time. Thus $u_N\to u$ in spacetime $L^2$, and $|u_N|^2\to\rho$ in spacetime $L^1$ by the bound $\||u_N|^2-|u|^2\|_1\le(\|u_N\|_2+\|u\|_2)\|u_N-u\|_2$. Every displayed measurement therefore passes to the limit without evaluating an infinite series pointwise.
- [Orthonormality of the sine basis on the unit interval](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md): for a finite sum, temporal orthogonality retains only pairs $(i,j)$ with $i^2-j^2=d$. The spatial product $e_i e_j$ is $L^{-1}$ times the difference of the cosines at frequencies $|i-j|$ and $i+j$. For $k>0$, the integral on $[0,L]$ of $\cos(k\pi x/L)$ times the cosine at any nonnegative integer frequency is $L/2$ for equal frequencies and zero otherwise, by the product-to-sum formula. The factor $2/T$ therefore produces $+c_i\overline{c_j}$ from a difference frequency and $-c_i\overline{c_j}$ from a sum frequency. At $d=0$ only $i=j$ survives and $k=2j$ selects its negative term. At $d=m^2-n^2>0$, all surviving pairs have $i>j$. For $k=m-n$, the other factor in $d=(i-j)(i+j)$ must be $d/k=m+n>k$. Since $i+j>i-j$, this forces $i-j=k$ and $i+j=d/k$, hence $(i,j)=(m,n)$. No negative term can enter, even when different pairs have the same energy gap. For example $5^2-1^2=7^2-5^2$, but differences $4$ and $2$ select the respective products. Passing to the limit proves both identities. If all populations vanish then $f=0$. Otherwise choose a nonzero coefficient and fix its phase to make it positive. The recovered products with this coefficient (or their complex conjugates) determine all other coefficients, including zeros. Conversely for the time average only equal indices survive: it is $\sum_j |c_j|^2 e_j(x)^2$ in $L^1(0,L)$, by the same truncation argument. This gives the claimed phase freedom and, by the diagonal formula, no further ambiguity in the populations.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=223), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.1, (6.2.5)–(6.2.9), printed pp. 213–214, for the forward modal time factors, eigenfunction expansion and initial coefficients. The joint temporal and spatial measurements, separation of coincident energy differences, and phase recovery are deductions here.
