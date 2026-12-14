# Spectral laws with the same heat variance curve

For a compactly supported probability law $\mu$ on $\mathbb R$ let $L_\mu(t)=\int e^{-tx}\,d\mu(x)$ and let

$$V_\mu(t)=L_\mu(2t)-L_\mu(t)^2,\qquad t>0.$$

This is the variance of the observable $e^{-tA}$ in a unit state with energy law $\mu$. The record is the **absolute variance** as a function of time, not the mean, the variance divided by the squared mean, or a normalized orbit overlap. It concerns only the spectrum seen in that state.

There is an exact description of **all pairs with equal records**. Given their midpoint probability $\rho=(\mu+\nu)/2$, let $X_1,X_2,\ldots$ be independent with common law $\rho$, and let $Q_\rho$ be the law of $\sum_{j\ge1}2^{-j}X_j$. Denote its distributional derivative by $DQ_\rho$, meaning $\langle DQ_\rho,\phi\rangle=-\int\phi'\,dQ_\rho$ for smooth compactly supported tests. The ordered pairs with midpoint $\rho$ and equal variance curves are precisely

$$\mu=\rho+cDQ_\rho,\qquad \nu=\rho-cDQ_\rho.$$

The parameter $c$ is real. Zero always works. For $c\ne0$ the necessary and sufficient condition is that $DQ_\rho$ be a finite signed measure and $|c|\,|DQ_\rho|\le\rho$ as measures. In particular a nonidentical partner with this midpoint exists exactly when $DQ_\rho=h\rho$ for a real essentially bounded $h$; the parameter interval is then $|c|\le1/\|h\|_\infty$. This is a **pairwise** parameterization; changing $c$ at a fixed midpoint need not preserve the common numerical curve across different pairs. One extra measurement, the mean energy, determines a compact law uniquely together with its variance curve, even without knowing a midpoint.

If both laws have finite support and are distinct, the only possibility is an exchange of the two probabilities on a common pair of distinct energy sites, allowing weights zero and one. In particular distinct point masses all have the same zero record. This discrete classification does not extend to general compact laws: the uniform midpoint on $[0,1]$ admits distinct partners with bounded, strictly positive densities there.

## Depends on

- [Fourier–Laplace transform](fourier-laplace.md): we use the real Laplace parameter with kernel $e^{-tx}$. Equivalently this is the Fourier–Laplace kernel of the link at $z=t/(2\pi i)$, integrated against the energy measure rather than necessarily against an integrable density. Compact support gives entire continuation in $t$, by termwise integration of the exponential series uniformly on bounded parameter sets. Signed differences of laws have the same convention.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the spectral calculus gives the two moments of $e^{-tA}$ as $L_\mu(t)$ and $L_\mu(2t)$: for a bounded self-adjoint $A$ the law is $\mu(B)=\|P_A(B)v\|^2$ with $\|v\|=1$. Conversely every compact probability law here is realized by multiplication by the energy on $L^2(\mu)$ and the constant unit vector. We can therefore work directly with laws.

Write $M=L_\rho$ and $D=(L_\mu-L_\nu)/2$. Subtracting the two variances gives the equality test $D(2t)=2M(t)D(t)$ for $t>0$. Also $D(0)=0$ and $D'(0)=c$ is half the mean of $\nu$ minus half the mean of $\mu$. Iterating down toward zero gives

$$D(t)=2^nD(t/2^n)\prod_{j=1}^n M(t/2^j)\ \longrightarrow\ c t\,L_{Q_\rho}(t).$$

Indeed the finite product is the transform of the corresponding partial weighted sum by independence. If the support of $\rho$ is contained in $[-R,R]$, those sums are bounded by $R$ and converge absolutely, hence their transforms converge to that of $Q_\rho$. In particular, with the same mean $c=0$ and $D=0$. For the converse note that $L_{Q_\rho}(2t)=M(t)L_{Q_\rho}(t)$ by separating the first independent summand and shifting the indices. Thus $ctL_{Q_\rho}(t)$ always solves the equality test.
- [Hausdorff moment determinacy on [0, 1]](../../integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md): to identify the derivative as a distribution, put $\eta=(\mu-\nu)/2$. Since $\eta$ and $Q_\rho$ have compact support, the identity $L_\eta(t)=ctL_{Q_\rho}(t)$ gives by differentiation at zero

$$\int P\,d\eta=-c\int P'\,dQ_\rho$$

for every polynomial $P$, including constants. For any smooth test $\phi$, choose a closed interval containing both supports, approximate $\phi'$ there uniformly by polynomials, then integrate them with the left endpoint value of $\phi$ fixed. Both these polynomial primitives and their derivatives converge uniformly to $\phi$ and $\phi'$ on the interval. Passing to the limit proves $\eta=cDQ_\rho$. Conversely the distributional identity gives that transform equality by testing $e^{-tx}$ multiplied by a smooth cutoff identically one near the supports. The total mass of the derivative is zero by the same cutoff argument. Thus whenever $cDQ_\rho$ is a signed measure, $\rho\pm cDQ_\rho$ are probabilities precisely when both are nonnegative, equivalently when its total variation is bounded by $\rho$. The asserted parameter interval follows from the Radon–Nikodym density; the derivative distribution is never identically zero since testing a cutoff equal to $x$ on the supporting interval gives $-1$.

For a direct mean-assisted reconstruction let $m_n=\int x^n\,d\mu$. For $n\ge2$, differentiation at zero yields

$$(2^n-2)m_n=(-1)^n V_\mu^{(n)}(0)+\sum_{k=1}^{n-1}\binom nk m_km_{n-k}.$$

The exact positive-time curve fixes those derivatives by analytic continuation; $m_0=1$ and the supplied $m_1$ start the recursion. Two candidate compact laws fit in a common interval. Their equal moments imply equality after affine rescaling to $[0,1]$ by compact moment determinacy. The supporting interval need not have been observed.

**Finite supports.** Suppose $D$ is not zero. In the finite exponential sum $D(t)=\sum d_x e^{-tx}$, let $u$ be the least energy with $d_u\ne0$, and in $M$ let $l$ be the least site with $\rho(\{l\})>0$. As $t\to+\infty$, the leading exponent in $D(2t)$ is $2u$ and in $2M(t)D(t)$ it is $l+u$, with nonzero coefficients $d_u$ and $2\rho(\{l\})d_u$. The equality forces $u=l$ and $\rho(\{l\})=1/2$. Entire continuation extends it to negative real times. Sending $t\to-\infty$ gives the same mass $1/2$ at the largest site. The two sites must differ: if there were just one, both laws would be its point mass. No midpoint mass remains elsewhere. Therefore the two probabilities are swapped on these sites. Conversely weights $w,1-w$ at $l,h$ give variance $w(1-w)(e^{-tl}-e^{-th})^2$, unchanged by swapping even at the endpoints of the weight interval.

**Continuous partners.** For uniform $\rho$ on $[0,1]$, the first two weighted summands in the dyadic average have densities $2\mathbf1_{[0,1/2]}$ and $4\mathbf1_{[0,1/4]}$. Their convolution is eight times the length of $[0,1/2]\cap[x-1/4,x]$, a continuous piecewise linear function with slopes bounded by eight. Its distributional derivative is an ordinary bounded function with no endpoint atoms. Convolution with the independent remaining probability gives $Q_\rho$ a density with derivative $h$ still bounded by eight: integrate the translated derivative against the remaining law, justified on compact tests by Fubini. Everything is supported in $[0,1]$. Thus $0<|c|<1/8$ gives the two bounded densities $1\pm c h$ on that interval, both strictly positive almost everywhere. They differ since the derivative is nonzero, yet have exactly the same heat variance curve. This demonstrates why finite exponential sums alone do not describe the general ambiguity.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for the state expectation and variance; §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral integral and norm identity. The dyadic derivative characterization, the domination and mean criteria, and the discrete and continuous ambiguity results are deductions here.
