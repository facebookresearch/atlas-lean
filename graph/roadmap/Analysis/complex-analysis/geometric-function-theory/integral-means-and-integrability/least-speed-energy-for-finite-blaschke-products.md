# Least boundary-speed energy for finite Blaschke products

Fix $N\ge1$ and $a$ in the open unit disk. Let $B$ range over finite Blaschke products of degree $N$ with $B(0)=a$. Write $B(e^{it})=e^{i\beta(t)}$ with an increasing real lift, and call $v(t)=\beta'(t)$ its boundary angular speed. Use $dm(t)=dt/(2\pi)$ on any full period. Put

$$P(y)=\frac{1-|a|^2}{|e^{iy}-a|^2},\qquad \phi_a(z)=\frac{z-a}{1-\bar a z}.$$

Under uniform **input** angle, the speed has a sharp minimum in convex order: for each finite convex $F:(0,\infty)\to\mathbb R$,

$$ \int F(v(t))\,dm(t)\ \ge\ \int P(y)\,F\big(N/P(y)\big)\,dm(y).$$

The same maps attain equality for every $F$: $B_\gamma(z)=\phi_a^{-1}(e^{i\gamma}z^N)$, $\gamma\in\mathbb R$. For any strictly convex $F$ these are the only minimizers. In particular the minimum quadratic energy and the common mean speed are

$$ E_*=N^2\frac{1+|a|^2}{1-|a|^2},\qquad \int v\,dm=N.$$

For the excess $\delta=\int v^2\,dm-E_*$ one has the quantitative rigidity estimate

$$\min_\gamma\ \max_{|z|\le1}|B(z)-B_\gamma(z)|\ \le\ 2\pi\frac{\max P}{\min P}\sqrt{\delta}.$$

For each fixed $N\ge2$ and $a$, the exponent $1/2$ cannot be increased. At $N=1$ every admissible map is already extremal.

## Depends on

- [Harmonic measure](../../../potential-theory/perron-method-and-harmonic-measure/is-harmonic-measure.md): on the disk, $P(y)dm(y)$ is harmonic measure at $a$. The right side is an expectation with this output-angle law, not a uniform average over output angles. Its mean for $F(v)=v$ agrees with the degree.

## Proof depends on

- [Dirichlet problem on a disc](../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): given any continuous real boundary test $f$, its Poisson extension $u$ is harmonic on the disk and continuous up to the circle with values $f$. Then $u\circ B$ is harmonic (locally $u$ is the real part of a holomorphic function) and continuous on the closed disk. By the mean value identity at zero, $\int f(B(e^{it}))dm(t)=u(a)=\int f(e^{iy})P(y)dm(y)$. Thus $B$ pushes uniform input angle to harmonic measure at $a$.

For a single Blaschke factor $(z-b)/(1-\bar b z)$ the derivative of its lifted argument on the circle is $(1-|b|^2)/|e^{it}-b|^2$ by logarithmic differentiation. It is positive and has average one. Adding over the $N$ factors (including repeated zeros) gives $v>0$ and $\beta(t+2\pi)=\beta(t)+2\pi N$. Let $u_1=\beta^{-1}$ denote a global real inverse lift. For $0\le y\le2\pi$, the $N$ sheets have inverse derivatives $d_j(y)=u_1'(y+2\pi j)>0$, $0\le j<N$. Each has speed $1/d_j$ at the corresponding input. Changing variables on the sheets shows that the output density is $\sum_j d_j(y)$. Comparison with the pushforward identity and continuity yields $\sum_j d_j=P$ pointwise. At a given output the conditional sheet weights under uniform input are therefore $d_j/P$, not $1/N$. Their weighted mean speed is $N/P$. Jensen's inequality gives the claimed integral bound, including for convex costs which are not increasing. The speeds for an individual map are bounded above and away from zero so all integrals exist.

For strictly convex $F$, equality requires $d_j=P/N$ on all sheets at every $y$: strict inequality at one angle would persist on an interval by continuity. Let $A(y)$ be an argument lift of $\phi_a(e^{iy})$; its derivative is $P(y)$. The equality condition is exactly $u_1'(y)=A'(y)/N$ for all real $y$, so $u_1(y)=(A(y)-\gamma)/N$ for a real constant $\gamma$. Inverting gives $\phi_a(B(e^{it}))=e^{i\gamma} e^{iNt}$. The maximum modulus principle extends the equality to the disk. Conversely the displayed products have this inverse derivative, degree $N$, and value $a$ at zero. For $F(v)=v^2$ the minimum equals $N^2\int 1/P\,dm$; expanding $|e^{iy}-a|^2$ and averaging gives $E_*$. For $N=1$ there is one sheet and its derivative must equal $P$.

**Exact deficit and uniform distance.** Set $d_*(y)=P(y)/N$, periodically extended. Using $\sum d_j=P$, expand squares pointwise to obtain

$$ \delta=\int \left(\sum_j\frac1{d_j}-\frac{N^2}{P}\right)dm=\int\sum_j\frac{(d_j-d_*)^2}{d_j d_*^2}\,dm.$$

Fix $\gamma$ by matching the inverse lift $u_*(y)=(A(y)-\gamma)/N$ to $u_1$ at zero. On an entire interval of length $2\pi N$, Cauchy–Schwarz and the deficit identity give

$$\int_0^{2\pi N}|u_1'-u_*'|\,dy\le (2\pi\delta)^{1/2}\left(\int_0^{2\pi N}u_1'(y)d_*(y)^2dy\right)^{1/2}\le 2\pi\max(d_*)\sqrt{\delta}.$$

The last inequality uses $u_1(2\pi N)-u_1(0)=2\pi$. The difference of the inverse lifts is periodic, so this bounds its supremum on the line. The inverse of $u_*$ has Lipschitz constant at most $1/\min d_*$. Comparing the forward lifts at $t=u_1(y)$ bounds their angular difference by $2\pi(\max P/\min P)\sqrt\delta$. Chord distance on the circle is no larger than angular difference, and the maximum modulus principle gives the same bound on the closed disk.

**Sharpness with the interior value fixed.** For real $0<\tau<1/2$ take $C_\tau(z)=z^{N-1}(z-\tau)/(1-\tau z)$ and $B_\tau=\phi_a^{-1}\circ C_\tau$. For $N\ge2$ they satisfy $C_\tau(0)=0$, $B_\tau(0)=a$ and $B_\tau$ is a degree-$N$ finite Blaschke product: it is rational, holomorphic near the closed disk and unimodular on the circle with winding $N$; factoring its $N$ interior zeros leaves a constant of modulus one by the maximum principle applied to the quotient and its reciprocal. The coefficient of $z^{N-1}$ in $C_\tau$ is $-\tau$. Consequently $\|C_\tau-e^{i\gamma}z^N\|_\infty\ge\tau$ for every $\gamma$ by Cauchy's coefficient bound. Since $\phi_a$ has bounded derivative on the closed disk, $\min_\gamma\|B_\tau-B_\gamma\|_\infty\ge c_a\tau$.

It remains to check that excess energy is only $O_{N,a}(\tau^2)$, not merely $O(\tau)$. On the input circle, the argument derivative of $C_\tau$ is $N-1+P_\tau(t)$ with $P_\tau(t)=(1-\tau^2)/|e^{it}-\tau|^2=1+O(\tau)$ uniformly. Since $C_\tau=\phi_a\circ B_\tau$, at output angle $y$ of $B_\tau$ and an inverse input $t$ one has $P(y)\beta_\tau'(t)=N-1+P_\tau(t)$. Hence each inverse derivative is $P(y)/(N+O(\tau))=d_*(y)+O_{N,a}(\tau)$ uniformly, and is bounded away from zero for small $\tau$. Substitution into the exact squared deficit proves the estimate. Together with the linear distance lower bound this rules out every exponent above $1/2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the disk Poisson formula. The conditional sheet calculation, convex-order minimum, equality classification, exact deficit and sharp rigidity estimate are deductions here.
