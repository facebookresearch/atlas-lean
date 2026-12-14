# Line heat sources from late peak positions and heights

A compactly supported positive Borel measure $\mu$ on the line, of **known** mass $M>0$, evolves by free heat flow with an unknown constant diffusivity $\kappa>0$. At known positive times $t_j\to\infty$ observe just a position $x_j$ of a global maximum and its height $h_j=u(t_j,x_j)$. If several points tie, any one may be reported. The spatial coordinate and the time and temperature scales are fixed. These data determine $\kappa$ and $\mu$ uniquely; neither a full spatial snapshot nor a bound on the source diameter is needed as input.

First recover the diffusivity and centroid $b$ from

$$L=\lim_j\sqrt{t_j}\,h_j,\qquad \kappa=\frac{M^2}{4\pi L^2},\qquad b=\lim_j x_j.$$

Set $s=1/(4\kappa t)$. Near $s=0$ the peak position extends to a real analytic function $b+D(s)$ with $D(0)=0$, and the height after multiplication by $\sqrt{4\pi\kappa t}/M$ extends to a real analytic $H(s)$ with $H(0)=1$. At fixed $M,\kappa,b$, the Taylor coefficients of $(D,H)$ through order $r\ge0$ and the central moments of $\mu/M$ through order $2r+1$ determine each other. At each positive order the new height coefficient gives the even moment and the new position coefficient gives the odd one, after subtracting explicitly determined lower terms. Thus the full germs identify the measure; no finite jet determines the next moment, even for smooth densities positive on the interior of the same compact interval.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): write $Y$ for a random position with law $\mu/M$. The heat profile is $M(4\pi\kappa t)^{-1/2}\mathbb E\exp[-s(Y-x)^2]$. We use this convolution also for atomic initial heat. It is positive, tends to zero at either spatial infinity, and its spatial derivative has the sign of $\mathbb E[(Y-x)e^{-s(Y-x)^2}]$. Hence a peak exists and every peak lies in the closed interval spanned by the support. For a single-point source the peak is always at that point and the normalized height is one.

## Proof depends on

- [Hausdorff positivity criterion](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md): let $[a,c]$ contain the support and let $b=\mathbb E Y$. On $[a,c]$ the normalized profile tends uniformly to one as $s\downarrow0$. Its stationarity equation tends uniformly to $b-x=0$. This proves the two displayed limits for any choices of peaks. In fact for all sufficiently small $s$ the derivative in $x$ of the stationarity equation is strictly negative throughout $[a,c]$: the integrand is $(-1+2s(Y-x)^2)e^{-s(Y-x)^2}$ and tends uniformly to $-1$. Only eventual uniqueness is needed below, not the exact forward time of a possible peak merger.

Put $Z=Y-b$, $m_j=\mathbb E Z^j$, so $m_0=1,m_1=0$. The entire function of two complex variables

$$G(s,d)=\mathbb E[(Z-d)e^{-s(Z-d)^2}]$$

is obtained by integrating a power series normally convergent on each compact set, since $Z$ is bounded. At $(0,0)$ it vanishes and $G_d=-1$. The analytic implicit function theorem gives the unique local solution $d=D(s)$; it is real for real $s$ by uniqueness and conjugation. The peak is on that branch by the centroid limit. Then $H(s)=\mathbb E e^{-s(Z-D(s))^2}$ is analytic too. Values on any sequence of distinct positive $s_j\to0$ determine both germs: for a series $V$, obtain $[s^k]V$ as the limit of $(V(s_j)-\sum_{i<k}[s^i]V\,s_j^i)/s_j^k$. Thus there is no regular-spacing condition. No claim about numerical conditioning of these limits is being made.

**Triangular inverse.** Use $[s^k]$ for ordinary power-series coefficients and $P_l(d)=\mathbb E[(Z-d)^l]=\sum_{i=0}^l\binom li m_i(-d)^{l-i}$. In particular $P_1(D)=-D$. Expanding the height and the zero of $G$ gives, for $r\ge1$,

$$ [s^r]H=\frac{(-1)^r}{r!}m_{2r}+\sum_{j=1}^{r-1}\frac{(-1)^j}{j!}[s^{r-j}]P_{2j}(D),$$

$$ [s^r]D=\frac{(-1)^r}{r!}m_{2r+1}+\sum_{j=1}^{r-1}\frac{(-1)^j}{j!}[s^{r-j}]P_{2j+1}(D).$$

Indeed the $j=r$ terms are evaluated at $D(0)=0$. In the height the $j=0$ term is the constant one; in the stationarity equation it contributes precisely $-D$. Every remaining term uses only moments through $2r-1$ and coefficients of $D$ through $r-1$. For example $H'(0)=-m_2$ and $D'(0)=-m_3$. Induction proves the claimed equivalence in both directions. The moments determine a compact probability uniquely: two compact candidates lie in some common compact interval, where polynomial approximation identifies all continuous test integrals. Translation by the recovered $b$ and multiplication by $M$ restore the original measure.

**Sharp finite-order examples.** Start with an even smooth probability density supported on $[-1,1]$, strictly positive inside. Choose a nonnegative, nonzero, even smooth bump $g$ supported strictly inside that interval. For $l\ge2$ add a sufficiently small positive or negative multiple of $g^{(l)}$. Both densities remain smooth and strictly positive in the interior, and have the original mass and zero mean. Integration by parts $l$ times leaves all moments of degree below $l$ unchanged and changes the moment of degree $l$ by that multiple of $(-1)^l l!\int g$. Taking $l=2r+2$ shows that the order-$r$ jet cannot determine even the next moment. For $r\ge1$ the choices $l=2r$ and $l=2r+1$ demonstrate the need for each of the two new coefficients: the even perturbation preserves the odd moment at $2r+1$ by parity, and the odd perturbation preserves $m_{2r}$. The lower terms in the two triangular equations are unchanged. In particular one can hold the entire other jet through order $r$ fixed in each example.

**Range test for exact samples.** Require positive heights, finite $b$ and finite $L>0$ from the stated limits. Compute $\kappa,s_j$, put $D_j=x_j-b$, $H_j=\sqrt{4\pi\kappa t_j}\,h_j/M$, and extract the coefficients of both candidate germs by the successive limits above, requiring all to exist with the stated constant terms. Apply the triangular inverse to compute the real $m_k$. Require there to be some $A>0$ such that

$$c_n=(2A)^{-n}\sum_{i=0}^n\binom ni A^{n-i}m_i,\qquad c_0=1,\qquad \sum_{i=0}^k(-1)^i\binom ki c_{n+i}\ge0\quad(n,k\ge0).$$

These are the one-dimensional Hausdorff conditions for $(Z+A)/(2A)$ on $[0,1]$. They are necessary since a true source has some finite support bound about its centroid. Conversely they construct a probability whose affine pushforward to $[-A,A]$ has the recovered moments by binomial inversion, and compact moment uniqueness makes this centered candidate independent of the successful choice of $A$. Shift it by $b$ and multiply by $M$. At **every** supplied time check that its Gaussian convolution takes the reported height at the reported point and nowhere exceeds that height. It is enough to check the maximum on the candidate's support interval hull by the spatial derivative sign; the convolution is defined everywhere. Require no uniqueness in this last test, since early readings may be tied. This resynthesis makes the test sufficient as well as necessary. In particular it does not silently treat a sequence with the correct asymptotic coefficients but different individual readings as a sample of the true analytic germs.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=116), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.1)–(3.2.3), printed p. 106, for the forward whole-line heat equation, convolution and Gaussian kernel. The late-peak reconstruction, triangular moment correspondence, smooth sharpness examples and sample consistency test are deductions here.
