# Information PDC as a coherence and its MIR

This page concerns the information partial directed coherence ($\iota$PDC) of a multichannel autoregressive signal, for example local field potentials or EEG from $K$ brain areas. It asks which two processes the $\iota$PDC from $j$ to $i$ is the coherence of, and which mutual information rate it measures when the signal is Gaussian.

**Setting.** Let $\mathbf x(n)=[x_1(n),\dots,x_K(n)]^{\top}$ be a zero-mean wide-sense stationary multichannel signal with autoregressive representation

$$\mathbf x(n)=\sum_{l\ge1}\mathbf A(l)\mathbf x(n-l)+\mathbf w(n),$$

where $a_{ij}(l)$ are the entries of the matrices $\mathbf A(l)$, and the innovations $\mathbf w(n)=[w_1(n),\dots,w_K(n)]^{\top}$ are zero-mean wide-sense stationary with positive definite covariance $\boldsymbol\Sigma_{\mathbf w}=\mathbf E[\mathbf w(n)\mathbf w(n)^{\top}]=(\sigma_{ij})$, so $\sigma_{ii}=\mathbf E[w_i(n)^2]$. For $\omega\in[-\pi,\pi)$, with $\mathrm j=\sqrt{-1}$ and $\delta_{ij}$ the Kronecker delta, let $\bar A_{ij}(\omega)=\delta_{ij}-\sum_{l\ge1}a_{ij}(l)e^{-\mathrm j\omega l}$ and $\bar{\mathbf a}_j=(\bar A_{1j},\dots,\bar A_{Kj})^{\top}$. The superscript $H$ denotes the conjugate transpose. Define the *information PDC* from $j$ to $i$:

$$\iota\pi_{ij}(\omega)=\frac{\bar A_{ij}(\omega)\,\sigma_{ii}^{-1/2}}{\sqrt{\bar{\mathbf a}_j^H(\omega)\boldsymbol\Sigma_{\mathbf w}^{-1}\bar{\mathbf a}_j(\omega)}}.$$

This reduces to the classical partial directed coherence when $\boldsymbol\Sigma_{\mathbf w}=I$.

For jointly wide-sense stationary series $u$ and $v$, $S_{uv}(\omega)$ is their cross-spectrum and $S_{uu}(\omega)$ is the autospectrum of $u$ (the Fourier transforms of the cross-covariance and autocovariance functions). The coherence is $C_{uv}(\omega)=S_{uv}(\omega)/\sqrt{S_{uu}(\omega)S_{vv}(\omega)}$. The mutual information rate of two series $u$ and $v$ is

$$\mathrm{MIR}(u,v)=\lim_{m\to\infty}\frac1{m+1}\mathbf E\Big[\log\frac{d\mathbf P(u(1),\dots,u(m),v(1),\dots,v(m))}{d\mathbf P(u(1),\dots,u(m))\,d\mathbf P(v(1),\dots,v(m))}\Big],$$

where $d\mathbf P$ is the joint or marginal probability density and $\mathbf E$ is the expectation under the joint law.

$\hat{\mathbf E}[u\mid\mathcal V]$ is the wide-sense conditional expectation: the orthogonal projection of $u$ in $L^2$ onto the closed linear span of the variables $\mathcal V$. So $\eta_j$ below is a projection residual, orthogonal to every conditioning variable. The literal conditional expectation would break the theorem for non-Gaussian signals: for $\mathbf A=0$, $w_1$ i.i.d. $N(0,1)$ and $w_2=w_1^2-1$, the innovations are uncorrelated with $\boldsymbol\Sigma_{\mathbf w}=\mathrm{diag}(1,2)$, yet $\mathbf E[w_2(n)\mid w_1(n)]=w_2(n)$ gives $\eta_2=0$, so $C_{w_2\eta_2}$ is undefined while $\iota\pi_{22}=1$. For Gaussian $\mathbf x$ the two notions coincide.

**Theorem.** Let $\eta_j(n)=x_j(n)-\hat{\mathbf E}[x_j(n)\mid x_l(m),\ l\neq j,\ m\in\mathbb Z]$ be the partialized process of $x_j$ given all other channels at all times. Then

$$\iota\pi_{ij}(\omega)=C_{w_i\eta_j}(\omega).$$

If $\mathbf x$ is Gaussian, the mutual information rate is

$$\mathrm{MIR}(w_i,\eta_j)=-\frac1{4\pi}\int_{-\pi}^{\pi}\log\big(1-|\iota\pi_{ij}(\omega)|^2\big)\,d\omega.$$

## Proof sketch

The Gelfand–Yaglom formula expresses the mutual information rate of two jointly Gaussian stationary series as $-\frac1{4\pi}\int\log(1-|C_{xy}|^2)$. The theorem identifies $\iota$PDC as a genuine coherence between specific processes, so its squared modulus is a frequency-resolved share of mutual information. A key step is the spectral identity $\bar{\mathbf a}_j^H\boldsymbol\Sigma_{\mathbf w}^{-1}\bar{\mathbf a}_j=S_{\eta_j\eta_j}^{-1}$, the inverse spectrum of the partialized process. So $\iota$PDC measures how much the innovation driving area $i$ shares with what is unique to area $j$ (direct, Granger-type influence). Normalizing by the full innovation covariance $\boldsymbol\Sigma_{\mathbf w}$, rather than the identity or its diagonal, is what makes this information-theoretic identification exact.

## Sources

- Daniel Y. Takahashi, Luiz A. Baccalá and Koichi Sameshima, "Information theoretic interpretation of frequency domain connectivity measures", *Biological Cybernetics* 103 (2010), 463–469, <https://doi.org/10.1007/s00422-010-0410-x>. Preprint version: arXiv:1012.0353 (2010), Theorem 1 and Corollary 1 (Section 3.1), <https://doi.org/10.48550/arXiv.1012.0353>.
