# A moving point heater from its final spatial measure

On $\mathbb R^d$, $d\ge1$, let heat diffuse with unknown constant real symmetric positive definite tensor $D$ (the generator is $\sum D_{ij}\partial_i\partial_j$). At the known observation time $T>0$ the heater's position is $c$. At age $s\in[0,T]$, meaning time $T-s$, its position was $c-sv$ for an unknown constant velocity $v$. A finite nonnegative measure $\mu$ on ages specifies the injected heat, with no other input or initial heat. The datum is the whole final spatial measure $Y$ in fixed spatial coordinates, not a list of point temperatures. An age-zero impulse is allowed. Write $N(z,V)$ for the Gaussian probability with mean $z$ and covariance $V$, including $N(z,0)=\delta_z$. The model is

$$Y=\int_{[0,T]}N(c-sv,2sD)\,d\mu(s).$$

For a nonzero **non-Gaussian** realizable snapshot, put $M=Y(\mathbb R^d)$, let $S$ be the supremum of the support of $\mu$ and let $\rho$ be the law of $s/S$ under $\mu/M$. Then $S>0$, and the data determine exactly

$$ M,\qquad c,\qquad w=Sv,\qquad B=SD,\qquad \rho.$$

Here and below Gaussian or Dirac refers to the law after dividing by $M$. The full set of compatible parameters is obtained by choosing **any** $0<S\le T$, setting $D=B/S$, $v=w/S$, and pushing $M\rho$ forward by $u\mapsto Su$ for the age history. The support of $\rho$ reaches one but need not have an atom there. Thus, for example, knowing the oldest age removes the one scale ambiguity. The source endpoint $c$ is identified even if no injection occurred there. The following reconstruction gives an exact range test as well as the exceptional parameter sets.

## Depends on

- [Heat Duhamel](heat-duhamel.md): a positive-age injection contributes its mass evolved for its elapsed time. For the measure-valued input in the statement we use this mild superposition; at age zero the heat step acts as the identity. This specifies the solution class and does not assert classical differentiability of a point source.

## Proof depends on

- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md): under the change of spatial coordinates $x=D^{1/2}y$ the isotropic heat kernel pushes forward to the Gaussian of covariance $2sD$. Translating its center to the source at the injection time gives the displayed mixture, also obtained against bounded continuous test functions by approximating the source measure by finite sums on ages. The weak continuity of the translated Gaussian in age includes the Dirac limit at zero. Each kernel has mass one, so $M=\mu([0,T])$. For $M>0$ use the directional log moment generating function of the normalized observation, $K_e(z)=\log\big(M^{-1}\int e^{ze\cdot x}\,dY(x)\big)$, for real $z$. A realizable record has all these exponential moments finite.

For a nonzero direction $e$ let $b_e=e^TBe>0$, $w_e=e\cdot w$, $c_e=e\cdot c$. At scaled age $u$ the scalar projection in direction $e$ has mean $c_e-u w_e$ and variance $2u b_e$. Completing the square in its one-dimensional Gaussian density gives exponential moment $\exp(z(c_e-u w_e)+u b_e z^2)$; the same expression at $u=0$ is the exponential moment of the endpoint atom. Averaging over ages gives

$$K_e(z)=c_e z+L(b_e z^2-w_e z),\qquad L(q)=\log\int_{[0,1]} e^{qu}\,d\rho(u).$$

**First: the diffusion scale.** As $q\to+\infty$, $L(q)/q\to1$. Indeed $u\le1$ gives the upper bound, and $\rho((1-\delta,1])>0$ gives a lower bound of slope $1-\delta$ for every $\delta>0$. Hence $b_e=\lim_{z\to+\infty}K_e(z)/z^2$. Coordinate directions and their pairwise sums recover the entries of the symmetric matrix $B$ by polarization.

**Second: the position at the oldest age.** Differentiation under the age integral gives $L'(q)$ as the exponentially tilted mean of $u$. It tends to one as $q\to+\infty$: the tilted probability of $u\le1-\delta$ is at most $e^{-q\delta/2}/\rho((1-\delta/2,1])$. Thus by the mean value theorem applied between $b_e z^2\pm w_e z$,

$$\beta_e:=\lim_{z\to+\infty}\frac{K_e(z)-K_e(-z)}{2z}=c_e-w_e.$$

If $w_e=0$ no mean value argument is needed. This limit identifies the projection of the source position at age $S$, without assuming that the heater actually fired at that age.

**Third: the velocity scale and endpoint.** Subtract $b_e z^2+\beta_e z$ from $K_e(z)$. The result is $(L(q)-q)|_{q=b_e z^2-w_e z}$. Unless $\rho=\delta_1$, the function $L(q)-q$ is strictly decreasing on the entire real axis, since its derivative is the tilted mean of $u-1$, strictly negative at every finite $q$. Therefore the adjusted log transform has a unique global maximum at $z_e=w_e/(2b_e)$ and is symmetric about that point. In particular the same maximum identifies even a zero component of the velocity. Using the coordinate directions gives all components of $w$ and $c$ by $w_e=2b_e z_e$, $c_e=\beta_e+w_e$. If a directional marginal were Gaussian its log transform would be quadratic, with precisely the quadratic and linear coefficients already subtracted; the residual would be constant. So no positive-age realization with $\rho\ne\delta_1$ can give a Gaussian snapshot or even a Gaussian marginal in a nonzero direction.
- [Hausdorff positivity criterion](../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md): to recover the age law explicitly, fix the first coordinate direction $e$. For $j=0,1,2,\ldots$ let

$$ z_j=\frac{w_e+\sqrt{w_e^2+4b_e j}}{2b_e},\qquad m_j=\exp(K_e(z_j)-c_ez_j).$$

Thus $m_j=\int e^{ju}\,d\rho(u)$ in the model: they are ordinary moments of $e^u\in[1,\exp(1)]$. Set $m'_k=(\exp(1)-1)^{-k}\sum_{j=0}^k\binom kj(-1)^{k-j}m_j$. These should be the moments of $(e^u-1)/(\exp(1)-1)$ in $[0,1]$. Require $m'_0=1$ and $\sum_{j=0}^l(-1)^j\binom lj m'_{k+j}\ge0$ for all $k,l\ge0$. The one-dimensional Hausdorff criterion gives a finite positive representing measure restricted to $[0,1]$; the displayed differences are its backward differences of order $l$ at index $k+l$. Its mass is $m'_0=1$, and [Hausdorff moment determinacy on \[0, 1\]](../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md) gives uniqueness on that interval. Push it forward by $x\mapsto\log(1+(\exp(1)-1)x)$ to obtain $\rho$.

**Full test for a non-Gaussian candidate.** Require $Y$ to be a finite positive measure of positive mass, with finite exponential moments in all directions. Require the limits in the first step to exist in the indicated finite set of directions and to give $B>0$. Require the odd limits and unique finite maximizers in steps two and three for the coordinate directions. Perform the moment test, check $\sup\operatorname{supp}\rho=1$ and $\rho\ne\delta_1$, then check the full consistency identity

$$M^{-1}\int e^{\theta\cdot x}\,dY(x)=e^{c\cdot\theta}\int e^{u(\theta^TB\theta-w\cdot\theta)}\,d\rho(u)\qquad(\theta\in\mathbb R^d).$$

The last test is essential: one-dimensional coordinate marginals alone do not prescribe the joint law. All tests have been proved necessary. Conversely the mixture built with any of the stated $S$ has this moment generating function. Equality for all real $\theta$ determines the spatial measure: in each direction the exponential moments give an entire function of the scalar argument (dominate on compact strips by the two endpoint real exponentials), so equality also holds on the imaginary axis. For example, alternate the two proposed spatial probabilities in a sequence. Its characteristic functions are identical, so [Lévy's continuity theorem](../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md) gives a weak limit. Its two constant subsequences must have the same limit, so the spatial laws agree. Its age measure has supremum of support exactly $S$, which proves the claimed scale freedom in both directions. Failure of any test rules out such a realization.

**Exceptions.** For a nondegenerate Gaussian snapshot of mean $m$ and covariance $V$, any realization must have positive oldest age and $\rho=\delta_1$, by the strict-maximum argument. Choose arbitrary $S\in(0,T]$ and $v\in\mathbb R^d$; all and only the solutions are $D=V/(2S)$, $c=m+Sv$, $\mu=M\delta_S$. A singular Gaussian other than a point mass cannot be realized: any positive amount of positive-age heat has a nondegenerate Gaussian contribution in every nonzero direction (the conditional variance there is $2s e^TDe>0$). For a Dirac snapshot $M\delta_z$ there can therefore be no positive-age mass, and all realizations have $\mu=M\delta_0$, $c=z$, with arbitrary $D>0$ and $v$. Finally $Y=0$ forces $\mu=0$ by conservation of mass and leaves all source and medium parameters arbitrary. No signed histories or independent drift of the medium are admitted in these identifications.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=114), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1.3, (3.1.18)–(3.1.20), printed pp. 104–105, for the whole-line forced heat convolution; §3.2.4, (3.2.18)–(3.2.24), printed p. 111, for isotropic multidimensional heat evolution and its product Gaussian kernel. The anisotropic moving-source mixture, the three inverse steps, the moment and range tests and the parameter classifications are deductions here.
