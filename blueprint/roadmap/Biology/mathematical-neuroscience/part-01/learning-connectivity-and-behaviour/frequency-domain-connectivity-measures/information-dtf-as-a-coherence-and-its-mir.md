# Information DTF as a coherence and its MIR

This page concerns the information directed transfer function ($\iota$DTF) of a multichannel signal with a moving-average representation, for example local field potentials or EEG from $K$ brain areas. It asks which two processes the $\iota$DTF from $j$ to $i$ is the coherence of, and which mutual information rate it measures when the signal is Gaussian.

**Setting.** Let $\mathbf x(n)=[x_1(n),\dots,x_K(n)]^{\top}$ be a zero-mean wide-sense stationary multichannel signal with autoregressive and moving-average representations

$$\mathbf x(n)=\sum_{l\ge1}\mathbf A(l)\mathbf x(n-l)+\mathbf w(n)=\sum_{l\ge0}\mathbf H(l)\mathbf w(n-l),$$

where $h_{ij}(l)$ are the entries of the matrices $\mathbf H(l)$, and the innovations $\mathbf w(n)=[w_1(n),\dots,w_K(n)]^{\top}$ are zero-mean wide-sense stationary with positive definite covariance $\boldsymbol\Sigma_{\mathbf w}=\mathbf E[\mathbf w(n)\mathbf w(n)^{\top}]=(\sigma_{ij})$. For $\omega\in[-\pi,\pi)$, with $\mathrm j=\sqrt{-1}$, let $\bar H_{ij}(\omega)=\sum_{l\ge0}h_{ij}(l)e^{-\mathrm j\omega l}$ and $\bar{\mathbf h}_i=(\bar H_{i1},\dots,\bar H_{iK})^{\top}$. The superscript $H$ denotes the conjugate transpose.

$\hat{\mathbf E}[u\mid\mathcal V]$ is the wide-sense conditional expectation: the orthogonal projection of $u$ in $L^2$ onto the closed linear span of the variables $\mathcal V$. Let $\zeta_j(n)=w_j(n)-\hat{\mathbf E}[w_j(n)\mid w_l(n),\ l\neq j]$ be the partialized innovation, a projection residual orthogonal to every $w_l(n)$ with $l\neq j$. Let $\rho_{jj}$ be its variance, $\rho_{jj}=\sigma_{jj}-\boldsymbol\sigma_{j\cdot}\boldsymbol\Sigma_{\cdot\cdot}^{-1}\boldsymbol\sigma_{j\cdot}^{\top}$, where $\boldsymbol\sigma_{j\cdot}$ is the row vector of covariances of $w_j(n)$ with the innovations $w_l(n)$, $l\neq j$, and $\boldsymbol\Sigma_{\cdot\cdot}$ is the covariance matrix of those innovations. Define the *information DTF* from $j$ to $i$:

$$\iota\gamma_{ij}(\omega)=\frac{\bar H_{ij}(\omega)\,\rho_{jj}^{1/2}}{\sqrt{\bar{\mathbf h}_i^H(\omega)\boldsymbol\Sigma_{\mathbf w}\bar{\mathbf h}_i(\omega)}}.$$

Its denominator is $S_{x_ix_i}(\omega)^{1/2}$, the square root of the spectrum of the target channel $x_i$. This reduces to the classical directed transfer function when $\boldsymbol\Sigma_{\mathbf w}=I$.

For jointly wide-sense stationary series $u$ and $v$, $S_{uv}(\omega)$ is their cross-spectrum and $S_{uu}(\omega)$ is the autospectrum of $u$ (the Fourier transforms of the cross-covariance and autocovariance functions). The coherence is $C_{uv}(\omega)=S_{uv}(\omega)/\sqrt{S_{uu}(\omega)S_{vv}(\omega)}$. The mutual information rate of two series $u$ and $v$ is

$$\mathrm{MIR}(u,v)=\lim_{m\to\infty}\frac1{m+1}\mathbf E\Big[\log\frac{d\mathbf P(u(1),\dots,u(m),v(1),\dots,v(m))}{d\mathbf P(u(1),\dots,u(m))\,d\mathbf P(v(1),\dots,v(m))}\Big],$$

where $d\mathbf P$ is the joint or marginal probability density and $\mathbf E$ is the expectation under the joint law.

The literal conditional expectation in place of $\hat{\mathbf E}$ would break the theorem for non-Gaussian signals: for $\mathbf A=0$, $w_1$ i.i.d. $N(0,1)$ and $w_2=w_1^2-1$, the innovations are uncorrelated with $\boldsymbol\Sigma_{\mathbf w}=\mathrm{diag}(1,2)$ and $\rho_{22}=2$, yet $\mathbf E[w_2(n)\mid w_1(n)]=w_2(n)$ gives $\zeta_2=0$, so $C_{x_2\zeta_2}$ is undefined while $\iota\gamma_{22}=1$. For Gaussian $\mathbf x$ the two notions coincide.

**Theorem.** With $\zeta_j$ the partialized innovation defined above,

$$\iota\gamma_{ij}(\omega)=C_{x_i\zeta_j}(\omega).$$

If $\mathbf x$ is Gaussian, the mutual information rate is

$$\mathrm{MIR}(x_i,\zeta_j)=-\frac1{4\pi}\int_{-\pi}^{\pi}\log\big(1-|\iota\gamma_{ij}(\omega)|^2\big)\,d\omega .$$

## Proof sketch

The Gelfand–Yaglom formula expresses the mutual information rate of two jointly Gaussian stationary series as $-\frac1{4\pi}\int\log(1-|C_{xy}|^2)$. The theorem identifies $\iota$DTF as a genuine coherence between specific processes, so its squared modulus is a frequency-resolved share of mutual information. So $\iota$DTF measures how much the activity of area $i$ shares with the new information injected at $j$ (total, direct plus indirect, influence). Normalizing by the full innovation covariance $\boldsymbol\Sigma_{\mathbf w}$, rather than the identity or its diagonal, is what makes this information-theoretic identification exact.

## Sources

- Daniel Y. Takahashi, Luiz A. Baccalá and Koichi Sameshima, "Information theoretic interpretation of frequency domain connectivity measures", *Biological Cybernetics* 103 (2010), 463–469, <https://doi.org/10.1007/s00422-010-0410-x>. Preprint version: arXiv:1012.0353 (2010), Theorem 2 and Corollary 2 (Section 3.2), <https://doi.org/10.48550/arXiv.1012.0353>.
