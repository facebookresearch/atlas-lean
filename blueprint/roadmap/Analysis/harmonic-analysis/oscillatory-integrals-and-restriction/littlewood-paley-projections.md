# Littlewood–Paley dyadic projections and square function

The Littlewood–Paley decomposition resolves a function on $\mathbb{R}^d$ into smooth dyadic frequency shells $\dot{P}_j f$ supported in annuli of radius $2^j$, together with its associated quadratic square function $Sf$.

Fix a dimension $d \ge 1$ and the Fourier transform convention

$$\widehat{f}(\xi) = \int_{\mathbb{R}^d} f(x) e^{-2\pi i x \cdot \xi}\,dx$$

for Schwartz functions $f \in \mathcal{S}(\mathbb{R}^d)$. Choose a radial smooth function $\varphi \in C_c^\infty(\mathbb{R}^d; [0, 1])$ supported in the closed annulus $\{\xi \in \mathbb{R}^d : 1/2 \le |\xi| \le 2\}$ such that

$$\sum_{j \in \mathbb{Z}} \varphi(2^{-j}\xi) = 1 \qquad \text{for every } \xi \in \mathbb{R}^d \setminus \{0\}.$$

For each integer $j \in \mathbb{Z}$, the homogeneous Littlewood–Paley projection $\dot{P}_j : \mathcal{S}(\mathbb{R}^d) \to \mathcal{S}(\mathbb{R}^d)$ is defined by $\widehat{\dot{P}_j f}(\xi) = \varphi(2^{-j}\xi)\widehat{f}(\xi)$. Setting $\psi(\xi) = 1 - \sum_{j \ge 1} \varphi(2^{-j}\xi)$ (with $\psi(0) = 1$, supported in $|\xi| \le 2$) defines the inhomogeneous low-frequency projection $P_{\le 0}$ via $\widehat{P_{\le 0} f} = \psi \widehat{f}$, yielding the identity $f = P_{\le 0} f + \sum_{j \ge 1} \dot{P}_j f$ in $\mathcal{S}(\mathbb{R}^d)$.

The homogeneous Littlewood–Paley square function of $f \in \mathcal{S}(\mathbb{R}^d)$ is the measurable nonnegative function

$$Sf(x) = \left( \sum_{j \in \mathbb{Z}} |\dot{P}_j f(x)|^2 \right)^{1/2}, \qquad x \in \mathbb{R}^d.$$

## Depends on

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Proof depends on

None.

## Sources

- E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton University Press (1970), Ch. IV, §5, [DOI: 10.1515/9781400883882](https://doi.org/10.1515/9781400883882).
- L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249 (2014), §6.2, [DOI: 10.1007/978-1-4939-1194-3](https://doi.org/10.1007/978-1-4939-1194-3).
