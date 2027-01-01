# Littlewood–Paley dyadic projections and square function

The Littlewood–Paley decomposition separates a Schwartz function $f$ into pieces $\dot{P}_j f$ whose Fourier transforms are supported in dyadic annuli. The square function combines their magnitudes pointwise.

Fix an integer $d \ge 1$ and use the Fourier transform convention

$$\widehat{f}(\xi) = \int_{\mathbb{R}^d} f(x) e^{-2\pi i x \cdot \xi}\,dx$$

for complex-valued Schwartz functions $f \in \mathcal{S}(\mathbb{R}^d)$, with Lebesgue measure. Choose a radial smooth function $\varphi \in C_c^\infty(\mathbb{R}^d; [0, 1])$ supported in the closed annulus $\{\xi \in \mathbb{R}^d : 1/2 \le |\xi| \le 2\}$ such that

$$\sum_{j \in \mathbb{Z}} \varphi(2^{-j}\xi) = 1 \qquad \text{for every } \xi \in \mathbb{R}^d \setminus \{0\}.$$

Set

$$\psi(\xi) = 1 - \sum_{j \ge 1} \varphi(2^{-j}\xi).$$

Then $\psi(0) = 1$ and $\psi$ vanishes for $|\xi| > 2$. There are homogeneous projections $\dot{P}_j$ for $j \in \mathbb{Z}$ and a low-frequency projection $P_{\le 0}$, all mapping $\mathcal{S}(\mathbb{R}^d)$ to itself, given by

$$\widehat{\dot{P}_j f}(\xi) = \varphi(2^{-j}\xi)\widehat{f}(\xi), \qquad \widehat{P_{\le 0} f}(\xi) = \psi(\xi)\widehat{f}(\xi).$$

For every such $f$, the partial sums converge in the Schwartz topology:

$$P_{\le 0} f + \sum_{j=1}^N \dot{P}_j f \longrightarrow f \qquad (N \to \infty).$$

The series under the square root converges at every $x \in \mathbb{R}^d$, and the homogeneous Littlewood–Paley square function

$$Sf(x) = \left( \sum_{j \in \mathbb{Z}} |\dot{P}_j f(x)|^2 \right)^{1/2}$$

is measurable and nonnegative.

## Sources

- E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton University Press (1970), Ch. IV, §5, [DOI: 10.1515/9781400883882](https://doi.org/10.1515/9781400883882).
- L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249 (2014), §6.2, [DOI: 10.1007/978-1-4939-1194-3](https://doi.org/10.1007/978-1-4939-1194-3).
