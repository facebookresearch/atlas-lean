# Uniform Fourier inversion on matched arcs for quasi-powers

This node covers the inversion step in the proof of the uniform local normal approximation for quasi-powers. Use the hypotheses of the [local limit law for quasi-powers](local-limit-law-for-quasi-powers.md) throughout the expansion. Take nonnegative integer-valued $X_n$ whose probability generating functions satisfy $p_n(u)=A(u)B(u)^{\beta_n}(1+O(\kappa_n^{-1}))$ uniformly on a fixed complex neighborhood of $1$ containing the entire inner arc. Assume $\beta_n,\kappa_n\to+\infty$, $A,B$ holomorphic there with $A(1)=B(1)=1$, and use a holomorphic logarithm of $B$ there with $\log B(1)=0$. Require $0<\theta_0<\pi$, $c>0$, $K>1$, $v(B)>0$, the bound $\Re\log B(e^{it})\le -ct^2$ on the inner arc $|t|\le\theta_0$ and, for all sufficiently large $n$, the bound $|p_n(e^{it})|\le K^{-\beta_n}$ on the outer arc $\theta_0\le|t|\le\pi$. The step estimates the coefficients $p_{n,k}=\frac1{2\pi}\int_{-\pi}^{\pi}p_n(e^{it})e^{-ikt}\,dt$ uniformly in $k$ by splitting the integral at $\theta_0$ and comparing the inner integral with the Gaussian density, with the floor of the local-limit convention. Flajolet and Sedgewick's proof of Theorem IX.14 does the corresponding step with the central range $|t|\le\beta_n^{-2/5}$, through the treatment of large powers in the proof of Theorem VIII.8, the bound (82) and the tails from Theorem IX.15; in the matched form the bound $\Re\log B(e^{it})\le -ct^2$ handles the rest of the inner arc, $\beta_n^{-2/5}\le|t|\le\theta_0$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)
- [Gaussian local convergence on the integer lattice](gaussian-unit-lattice-local-limit.md)

## Proof depends on

- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier coefficients of the discrete-time Fourier transform](../../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-dtft.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Expansion

- Under the matched-arc hypotheses above, define, for real $y$, the probability $p_{n,y}$ in the local-limit bound (81) as $p_{n,\lfloor y\rfloor}$ (used without proof in Flajolet and Sedgewick, 2009, Section IX.9, Definition IX.4, Eq. (81), p. 695).
- Prove that $p_{n,k}=\frac1{2\pi}\int_{-\pi}^{\pi}p_n(e^{it})e^{-ikt}\,dt$ for every integer $k\ge0$ (stated without proof in Flajolet and Sedgewick, 2009, Section IX.9, Eq. (83), p. 696).
- Prove that the [mean and variance](quasi-power-moments.md) of $X_n$ satisfy $\mu_n=\beta_nm(B)+m(A)+O(\kappa_n^{-1})$ and $\sigma_n^2=\beta_nv(B)+v(A)+O(\kappa_n^{-1})$ (Flajolet and Sedgewick, 2009, Section IX.5, Theorem IX.8, Eq. (29), p. 645).
- Prove that $\left|\frac1{2\pi}\int_{\theta_0\le|t|\le\pi}p_n(e^{it})e^{-ikt}\,dt\right|\le K^{-\beta_n}$ for every integer $k$ and all sufficiently large $n$ (stated without proof in Flajolet and Sedgewick, 2009, Section IX.9, proof of Theorem IX.14, p. 696).
- Prove that there is $c'>0$ with $\left|\frac1{2\pi}\int_{\beta_n^{-2/5}\le|t|\le\theta_0}p_n(e^{it})e^{-ikt}\,dt\right|=O\!\left(e^{-c'\beta_n^{1/5}}\right)$ uniformly in the integer $k$ (used without proof in Flajolet and Sedgewick, 2009, Section IX.9, proof of Theorem IX.14, p. 696).
- Prove that, uniformly for $x$ in [compact subsets](../../../../../Topology/compactness/compact-subsets/compact-subset.md) of $\mathbb R$, the central-range integral $\frac1{2\pi}\int_{|t|\le\beta_n^{-2/5}}p_n(e^{it})e^{-ikt}\,dt$ with $k=\lfloor\mu_n+x\sigma_n\rfloor$ equals $\frac1{\sigma_n\sqrt{2\pi}}e^{-x^2/2}+o(\sigma_n^{-1})$ (stated without proof in Flajolet and Sedgewick, 2009, Section IX.9, proof of Theorem IX.14, p. 696).
- Prove that $\sup_{|x|\ge M}\sigma_np_{n,\mu_n+x\sigma_n}$ and $\sup_{|x|\ge M}\frac1{\sqrt{2\pi}}e^{-x^2/2}$ tend to $0$ as $M\to\infty$, uniformly over sufficiently large $n$ with $0<\sigma_n<\infty$ (stated without proof in Flajolet and Sedgewick, 2009, Section IX.9, proof of Theorem IX.14, p. 697).
- Prove that the bound (81) holds with speed $\epsilon_n=O(\beta_n^{-1/2}+\kappa_n^{-1})$ (stated without proof in Flajolet and Sedgewick, 2009, Section IX.9, proof of Theorem IX.14, p. 697).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.9, Definition IX.4, Eq. (81), printed p. 695, and the proof of Theorem IX.14, Eq. (83), printed pp. 696–697; §VIII.8, central-arc estimates in the proof of Theorem VIII.8, printed pp. 587–588](https://ac.cs.princeton.edu/home/AC.pdf).
- [Authors' errata, printed p. 588](https://ac.cs.princeton.edu/errata): the central-arc integral in the proof of Theorem VIII.8.
