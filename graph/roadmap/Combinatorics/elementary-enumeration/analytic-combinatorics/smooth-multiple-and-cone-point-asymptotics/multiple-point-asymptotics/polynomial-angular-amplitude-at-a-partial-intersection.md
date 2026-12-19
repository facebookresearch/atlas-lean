# Polynomial angular amplitude at a partial intersection

**Lemma (Pemantle, Wilson and Melczer, §10.2, proof of Theorem 10.15, p. 318).** Write $z=(z_1,\ldots,z_d)$ for the coordinates on $\mathbb C^d$. Let $Q_1,\ldots,Q_k$ be ordered holomorphic defining functions vanishing at $p\in(\mathbb C^\times)^d$, with zero sets meeting transversely at $p$ and $1\le k<d$. Let $F=P/\prod_{j=1}^k Q_j^{m_j}$, where each $m_j$ is a positive integer and $P$ is holomorphic with $P(p)\ne0$. Put $n=d-k$ and $M=\sum_{j=1}^k(m_j-1)$. Choose retained coordinate indices $1\le\pi_1<\cdots<\pi_n\le d$ so that $(Q_1,\ldots,Q_k,z_{\pi_1}-p_{\pi_1},\ldots,z_{\pi_n}-p_{\pi_n})$ is a local chart. On $S=\{Q_1=\cdots=Q_k=0\}$, let $z(\theta)$ be the point with $z_{\pi_a}(\theta)=p_{\pi_a}e^{i\theta_a}$ for $1\le a\le n$, where $\theta$ ranges over a small compact neighborhood $N$ of $0$ in $\mathbb R^n$. Let $C$ be the lift in the mixed chart of the product of small positively oriented normal circles and this angular patch. Use the product orientation with the normal circles in $Q_1,\ldots,Q_k$ order followed by the angles in $\theta_1,\ldots,\theta_n$ order.

Fix $\rho\in\mathbb R^d$ with $\sum_{l=1}^d|\rho_l|=1$ and take $r=\lambda\rho\in\mathbb Z^d$ with $\lambda>0$. Set $\phi(\theta)=\sum_{l=1}^d\rho_l\log(z_l(\theta)/p_l)$ with each logarithm zero at $\theta=0$. Write $z^s=\prod_{l=1}^d z_l^{s_l}$ for integer vectors $s$ and $\mathbf1=(1,\ldots,1)$. There are analytic amplitudes $A_0,\ldots,A_M$ on a neighborhood of $N$, independent of $\lambda$, such that

$$\frac{1}{(2\pi i)^d}\int_C F(z)z^{-r-\mathbf1}\,dz_1\wedge\cdots\wedge dz_d=\frac{p^{-r}}{(2\pi)^n}\int_N e^{-\lambda\phi(\theta)}\left(\sum_{b=0}^M\lambda^b A_b(\theta)\right)\,d\theta_1\cdots d\theta_n.$$

The normal-torus calculation in the proof of Theorem 10.15 leaves $z^{-r}$ times a polynomial in $r$ with holomorphic coefficients on $S$, multiplying the ordered form $\bigwedge_{a=1}^n(dz_{\pi_a}/z_{\pi_a})$. The $j$-th normal residue uses $m_j-1$ derivatives; each derivative on the exponential factor can contribute at most one power of $r$. The mixed normal coefficient formula therefore gives the degree bound $M$ directly: the total number of normal derivatives is the sum of the multiplicities minus $k$. Theorem 10.12 treats the full intersection $k=d$ only; for the general case see C.24 of the book, with C.22 for the differentiation. Substituting $r=\lambda\rho$ gives the amplitudes $A_b$. In angular coordinates, $dz_{\pi_a}/z_{\pi_a}=i\,d\theta_a$ and $z(\theta)^{-r}=p^{-r}e^{-\lambda\phi(\theta)}$, giving the displayed identity.

## Depends on

- [Mixed coordinates for transverse divisors](mixed-coordinates-for-transverse-divisors.md)

## Proof depends on

- [Normal torus integral at transverse poles](normal-torus-integral-at-transverse-poles.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Appendix C, C.22 and C.24 (differentiation and the residue in the general case); §10.2, proof of Theorem 10.15, printed p. 318 (tangential angular integral); compare Theorem 10.12, printed pp. 316–317, for the full intersection. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=318).
