# Radon slices and sharp gains for velocity averaging

Let $0\ne w\in C_c^\infty(\mathbb R^2;\mathbb C)$ be a window in planar velocity space. For $e\in S^1$ let $H_e(p)$ be the integral of $|w|^2$ over $v\cdot e=p$ with ordinary arclength, and write $M=\max_{e,p} H_e(p)$. Use Lebesgue measure, angular frequencies, and the mass-one line Poisson kernel $P_h(p)=h/[\pi(h^2+p^2)]$ for $h>0$.

For $t\in\mathbb R$, $x,v\in\mathbb R^2$, put $D=\partial_t+v\cdot\nabla_x$ and $A_w f=\int\overline{w(v)}f(t,x,v)\,dv$. Assume $f,Df\in L^2(dt\,dx\,dv)$, the latter in distributions. At temporal/spatial frequency $(\tau,\xi)=(-\rho s,\rho e)$, $\rho>0$, define the **squared block gain** at graph weight $\lambda>0$ as

$$
 G_{\rho,\lambda}(e,s)=\sup_{g\ne0}\frac{\rho\,|\int\overline w g\,dv|^2}{\int(\lambda+\lambda^{-1}|\tau+v\cdot\xi|^2)|g(v)|^2\,dv},
$$

where the supremum is over finite denominators. Then

$$
 G_{\rho,\lambda}(e,s)=\pi(P_{\lambda/\rho}*H_e)(s).
$$

Knowing these gains for every $e,s$ at **one fixed pair** $(\rho,\lambda)$ determines $|w|^2$ uniquely, but cannot distinguish windows with the same modulus. Moreover the optimal constant in the spacetime estimate is

$$
 \big\||D_x|^{1/2} A_w f\big\|_{L^2(dt\,dx)}^2\le 2\pi M\,\|f\|_{L^2(dt\,dx\,dv)}\,\|Df\|_{L^2(dt\,dx\,dv)}.
$$

Here $|D_x|^{1/2}$ multiplies by $|\xi|^{1/2}$. No nonzero $f$ attains equality. The block supremum, in contrast, is attained at each fixed nonzero spatial frequency.

## Depends on

- [Radon transform on the plane](radon.md): write $e^\perp=(-e_2,e_1)$. The slice profile is $H_e(p)=\int_{\mathbb R}|w(pe+q e^\perp)|^2\,dq$. The integrals are ordinary finite integrals because $w$ is smooth and compactly supported. All profiles have support in a common bounded interval; their values are continuous jointly in $e,p$ by domination in $q$ on a fixed compact interval. Thus $M$ exists, and it is positive since $w$ is nonzero.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): take the unitary angular transform in $(t,x)$ only, with phase $e^{-i(t\tau+x\cdot\xi)}$ and factor $(2\pi)^{-3/2}$; this is the ordinary-frequency isometry after rescaling. The distributional derivative $Df$ becomes $i(\tau+v\cdot\xi)\widehat f$. This follows by integration by parts on Schwartz tests in spacetime with bounded velocity support and then distributional duality; testing on increasing velocity balls identifies the multiplier globally. Thus the graph norm squared $\lambda\|f\|_2^2+\lambda^{-1}\|Df\|_2^2$ is the integral of the block denominators. Pairing against $w$ commutes with the partial transform, first on finite sums of tensor products and then by boundedness on $L^2$.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): write $q(v)=\lambda+\lambda^{-1}|\tau+v\cdot\xi|^2$. Weighted Cauchy–Schwarz gives $|\int\bar w g|^2\le(\int |w|^2/q)(\int q|g|^2)$, with equality for $g=w/q$. This is nonzero and admissible since $q\ge\lambda>0$. In coordinates $v=pe+u e^\perp$ the Jacobian is one and $\tau+v\cdot\xi=\rho(p-s)$. Hence the block gain is $\int H_e(p)\rho\lambda/[\lambda^2+\rho^2(p-s)^2]dp$, the stated Poisson smoothing. As $P_h$ is strictly positive everywhere with integral one, and $H_e$ vanishes outside a bounded interval, every finite-frequency block gain is strictly smaller than $\pi M$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): for inversion let $\mathcal F_0$ denote the unnormalized line transform with phase $e^{-ipz}$. Directly integrating on the two half-lines gives $(2\pi)^{-1}\int e^{ipz} e^{-h|z|}\,dz=P_h(p)$, hence $\mathcal F_0 P_h(z)=e^{-h|z|}$ by Fourier inversion. The convolution integral is absolutely integrable in both variables; Fubini therefore yields

$$
 \mathcal F_0 H_e(z)=\pi^{-1} e^{(\lambda/\rho)|z|}\,\mathcal F_0[G_{\rho,\lambda}(e,\cdot)](z).
$$

There is no zero multiplier to hide any frequency. This recovers the profile from exact data, without claiming bounded deconvolution in a noisy norm.
- [Fourier slice theorem and injectivity of the Radon transform on Schwartz functions](radon-can-be-diagonalized-and-pseudo-inv.md): the unnormalized two-dimensional transform of $|w|^2$ at $z e$ is precisely $\mathcal F_0 H_e(z)$ by the same change of variables. All directions and all $z$ give the full transform of this smooth compactly supported density, so Fourier inversion recovers it. Conversely, the gains depend only on $|w|^2$. For instance, multiplying by $e^{iv_1}$ changes the phase nontrivially on some open subset where $w\ne0$ and leaves all gains unchanged. This nonuniqueness is not restricted to a single unknown constant phase.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for each $\lambda>0$ integrate the block bound using Plancherel. The set $\xi=0$ has measure zero. This gives the upper bound $\pi M(\lambda\|f\|_2^2+\lambda^{-1}\|Df\|_2^2)$, strictly for nonzero $f$: the block denominator is positive on a set of positive frequency measure and its coefficient is strictly less than $\pi M$ there. If $Df=0$, the transformed $f$ is supported on $\tau+v\cdot\xi=0$, a null set by Fubini in $\tau$; hence $f=0$. Otherwise take $\lambda=\|Df\|_2/\|f\|_2$ to get the claimed strict product inequality.

To prove sharpness choose $e_*,s_*$ attaining $M$ and fix $\lambda=1$. As $\rho\to\infty$, the block value tends to $\pi M$: substitute $p=s_*+(1/\rho)y$ in the Poisson integral and apply dominated convergence with majorant $M/[\pi(1+y^2)]$. For each fixed $\rho$, the block gain is continuous as a function of $(\tau,\xi)$ near $(-\rho s_*,\rho e_*)$, by domination of the defining velocity integral on the compact support of $w$. For integers $j\ge1$ choose $\rho_j$ so the center gain exceeds $\pi M-1/j$ and a bounded frequency ball of positive measure around it on which the gain exceeds $\pi M-2/j$. Define a packet by the inverse partial Fourier transform of $\mathbf1_{\mathrm{ball}}(\tau,\xi)w(v)/(1+|\tau+v\cdot\xi|^2)$. It is nonzero with finite graph norm. Each occupied block attains its local optimum, so the squared output divided by $\|f\|_2^2+\|Df\|_2^2$ exceeds $\pi M-2/j$. The product of these two norms is at most half that sum. Hence the packet product quotients approach $2\pi M$ by the already proved upper bound. This establishes optimality without confusing an individual Fourier block with an $L^2$ spacetime input.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=194), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.1, Theorems 5.2.2(iii) and 5.2.3(iii), printed pp. 184–186, for Plancherel and the derivative rule; §5.2.3, Example 5.2.1(c), printed p. 187, for the transform of a two-sided exponential; Definition 5.2.A.1, printed p. 189, for the multidimensional convention. Computing the transform of the two-sided exponential is also posed as an exercise in Problem 2(a) of Chapter 5, printed pp. 195–196; transforming the reciprocal quadratic is posed as an exercise in Problem 3(a), printed p. 196. Verifying the Fourier transform/adjoint inverse identities is posed as an exercise in Problem 1(a), printed p. 195, and their multidimensional version is posed as an exercise in Problem 7(a), printed p. 197. The gain identity, fixed-scale inverse result, sharp spacetime constant, packet construction and nonattainment are deductions here.
