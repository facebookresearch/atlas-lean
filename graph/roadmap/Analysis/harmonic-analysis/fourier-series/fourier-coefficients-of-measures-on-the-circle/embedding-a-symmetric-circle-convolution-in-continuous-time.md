# Embedding a symmetric circle convolution in continuous time

Let $\mu$ be a Borel probability measure on $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ invariant under $x\mapsto-x$. Write $a_n=\int e^{inx}\,d\mu(x)$ for $n\in\mathbb Z$, so $a_0=1$ and $a_{-n}=a_n$ is real. We seek symmetric probability measures $\mu_t$, $t\ge0$, weakly continuous in $t$, such that $\mu_0=\delta_0$, $\mu_1=\mu$ and $\mu_t*\mu_s=\mu_{t+s}$. Here convolution adds angles modulo $2\pi$.

Such an embedding exists **if and only if** both tests below hold:

1. $a_n>0$ for every integer $n$.
2. With $\psi_n=-\log a_n$ and $b_n=(\psi_{n+1}+\psi_{n-1}-2\psi_n)/2$, every Toeplitz matrix $(b_{j-k})_{0\le j,k\le N}$ is positive semidefinite, for every $N\ge0$.

When these tests pass, the embedding is unique **within the symmetric class**, and $\widehat\mu_t(n)=e^{-t\psi_n}$. There is a unique finite positive even measure $\nu$ on $\mathbb T$ with $\widehat\nu(n)=b_n$. Write $D=\nu(\{0\})$ and $d\Lambda(x)=d\nu(x)/(1-\cos x)$ off zero, with $\Lambda(\{0\})=0$. The multiplier exponent is exactly

$$
 \psi_n=D n^2+\int_{\mathbb T\setminus\{0\}}(1-\cos(nx))\,d\Lambda(x).
$$

Here $D$ is the coefficient of circle heat evolution; $\Lambda$ is an even jump measure, finite away from zero with $\int(1-\cos x)d\Lambda<\infty$. Both parts are determined by the one-step law. In particular

$$
 D=\lim_{N\to\infty}\frac1N\sum_{n=1}^N b_n.
$$

Strict positivity of the Fourier multipliers alone is not sufficient.

## Depends on

- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md): we use the positive sign for the coefficients of a measure. Symmetry removes the sine part and gives $a_n=\int\cos(nx)\,d\mu$. Weak continuity means continuity of the integral of each continuous circle test. In particular it implies continuity of each character coefficient.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): multiplying the two character integrals gives $\widehat{\eta*\xi}(n)=\widehat\eta(n)\widehat\xi(n)$ by Fubini on finite measures. If an embedding exists, $c(t)=\widehat\mu_t(n)$ at fixed $n$ is real and continuous, $c(0)=1$, and $c(t)=c(t/2)^2\ge0$. It cannot vanish at a finite time: repeated halving would produce zeros tending to zero. Thus $\log c$ is a real continuous additive function on nonnegative time, equal to $t\log c(1)$ first on rationals and then everywhere. This proves strict positivity and gives $c(t)=e^{-t\psi_n}$.

For $t>0$ the measure $t^{-1}(1-\cos x)d\mu_t(x)$ is positive. Its $n$th coefficient is

$$
 \frac{e^{-t\psi_n}-\tfrac12(e^{-t\psi_{n+1}}+e^{-t\psi_{n-1}})}{t}\longrightarrow b_n.
$$

The Toeplitz quadratic form of any positive measure is the integral of the squared modulus of a trigonometric polynomial, hence nonnegative. Taking the limit in each finite matrix proves the second test, without any tail regularity or pre-existing jump representation.
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md): we give the needed circle representation directly. For a real even sequence $b$ passing the Toeplitz test, define the trigonometric polynomial

$$
 p_N(x)=\sum_{|n|\le N}\left(1-\frac{|n|}{N+1}\right)b_n e^{-inx}.
$$

It is nonnegative: it is the Toeplitz form of $(1,e^{ix},\ldots,e^{iNx})$ divided by $N+1$ (group the pairs with fixed $j-k$). Its integral against $dx/(2\pi)$ is $b_0$, and its $n$th coefficient tends to $b_n$ at every fixed $n$ by character orthogonality. Finite measures on the circle agreeing on all characters agree on continuous tests, since Fejér sums approximate each continuous test uniformly. They are therefore equal as Borel measures. This same density argument implies that on a family with uniformly bounded mass, convergence of all coefficients to those of a fixed finite measure implies weak convergence. If $b_0=0$, all the nonnegative $p_N$ vanish, so all $b_n$ are zero and the zero measure represents them.
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md): for $b_0>0$ normalize the measures $p_N(x)dx/(2\pi)$ by $b_0$. They are probabilities on a compact metric circle and hence tight. Weak compactness gives a cluster point, which, upon multiplication by $b_0$, has coefficients $b_n$ and is even. This constructs $\nu$ and the preceding uniqueness argument identifies it. One may equivalently take a weakly convergent subsequence: the weak topology on probabilities here is metrizable by a summably weighted sum of differences of the character coefficients, by uniform approximation of continuous tests.

Define $K_n(x)=(1-\cos nx)/(1-\cos x)$ off zero and $K_n(0)=n^2$. For each fixed $n$ this is continuous and bounded (at zero use the ratio of squared sines). The half second difference in the integer index of $K_n$ is $\cos(nx)$ off zero by the cosine addition formula, and is $1$ at zero. Thus $h_n=\int K_n\,d\nu$ has half second difference $b_n$. Both $h$ and $\psi$ are even and vanish at $n=0$. Their difference has vanishing second differences, hence constant first differences, and must vanish by evenness and its origin value. This proves the displayed exponent and the stated integrability of the jump measure. Conversely any such pair $D,\Lambda$ gives the same $b$ as the Fourier coefficients of $D\delta_0+(1-\cos x)\Lambda$; uniqueness of $\nu$ therefore establishes recovery without identifying a jump at angle zero.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): to construct the semigroup, truncate $\Lambda$ to $|x|\ge\epsilon$ in the representative interval $(-\pi,\pi]$. To account for $D$ add two atoms of equal mass $D/[2(1-\cos\epsilon)]$ at $\pm\epsilon$, for $0<\epsilon<\pi$. Denote this finite even measure by $J_\epsilon$ and its mass by $m_\epsilon$. At time $t$ use the probability

$$
 \rho_{t,\epsilon}=e^{-tm_\epsilon}\sum_{j\ge0}\frac{t^j}{j!}J_\epsilon^{*j},\qquad J_\epsilon^{*0}=\delta_0.
$$

The terms are positive and their masses sum to one, including if $J_\epsilon=0$. By the convolution coefficient rule and the exponential series its $n$th coefficient is $\exp[-t\int(1-\cos nx)dJ_\epsilon]$. The added atomic part of the exponent tends to $Dn^2$ before multiplication by $t$. The truncated jump contribution tends to the full one by bounded convergence of $K_n$ against the finite measure $\nu$ off zero. Thus these coefficients tend to $e^{-t\psi_n}$ for each $n$. Compactness supplies a limiting probability at each $t$ as above; uniqueness of the coefficients makes it independent of the truncation sequence. It is symmetric, gives $\delta_0$ at $t=0$ and $\mu$ at $t=1$. Coefficient multiplication proves the semigroup identity. For any $t_j\to t$ the coefficients converge by the exponential formula, hence the measures converge weakly. Any symmetric embedding must have these very coefficients, proving uniqueness. Separating the two factors in the construction shows that the Gaussian part has multipliers $e^{-tDn^2}$, exactly the periodic heat multipliers (the identity if $D=0$).

Finally the average $N^{-1}\sum_{n=1}^N e^{inx}$ has modulus at most one, equals one at zero, and tends to zero elsewhere by the finite geometric sum. Integrating against $\nu$ and passing to the limit recovers $D$ as claimed. For an example where the positivity test alone passes, take $\mu=(1-p)\delta_0+(p/2)(\delta_{\pi/2}+\delta_{-\pi/2})$ with $0<p<1/2$. Its coefficients are $1-p+p\cos(n\pi/2)>0$. Put $u=-\log(1-p)$ and $v=-\log(1-2p)$. Then $b_0=u$, $b_2=u-v$, and $v>2u$ since $(1-p)^2>1-2p$. Thus $|b_2|>b_0$, violating the Toeplitz minor with indices $0,2$. Symmetry of the embedding is essential to the uniqueness statement: the mass at zero at time one admits the nonsymmetric rotating embedding $t\mapsto\delta_{2\pi t}$ as well as the symmetric constant one.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22), printed p. 162, for normalization and orthogonality of the Fourier characters. The embedding test, circle measure construction, identification of the Gaussian and jump parts, and the existence, weak continuity and symmetric uniqueness conclusions are deductions here.
