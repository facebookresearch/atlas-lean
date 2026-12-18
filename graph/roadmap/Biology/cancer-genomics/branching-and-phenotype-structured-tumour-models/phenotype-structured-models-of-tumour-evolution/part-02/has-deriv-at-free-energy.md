# Energy identity of the multiphase Cahn–Hilliard–Darcy model

Let $I \subseteq \mathbb R$
be open, let $\Omega \subseteq \mathbb R^d$ be open and bounded, let $P$ be model data (`Model`:
$K, A, B > 0$ and smooth $\Psi$, $a$, $N$, $C$, $D$), and let the fields
$X = (v, p, \varphi, \mu, \sigma)$ be a smooth solution on $I \times \Omega$
(`IsSmoothSolution`: every field is smooth on $\mathbb R \times \mathbb R^d$, and
$\sum_i \varphi_i = 1$ and the five equations of the model hold at every
$(t, x) \in I \times \Omega$). Then at every $t \in I$ the free energy
$\mathcal E(t)=\int_\Omega A\,\Psi(\varphi) + B\,a(\varphi, \nabla\varphi) + N(\varphi, \sigma)\,dx$
has the derivative

$$\frac{d\mathcal E}{dt} = \int_\Omega \Big( -C\nabla(\mathbb P\mu) : \nabla(\mathbb P\mu) -
D\nabla N_{,\sigma} : \nabla N_{,\sigma} - \frac{|v|^2}{K} +
S \cdot N_{,\sigma} + U \cdot \mathbb P\mu -
(\mathbf 1 \cdot U)\big(\varphi \cdot \mathbb P\mu + \sigma \cdot N_{,\sigma} - N - p\big) +
\operatorname{div} F \Big)\,dx,$$

where $F$ is the energy flux `energyFlux`,

$$F = (C\nabla(\mathbb P\mu))^\top \mathbb P\mu +
B (\mathbb P a_{,\nabla\varphi})^\top \partial_t\varphi +
(D\nabla N_{,\sigma})^\top N_{,\sigma} - (N + p)\,v;$$

the term
$\int_\Omega \operatorname{div} F\,dx$ takes the place of the source's boundary integrals.

## Sources

- H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018), arXiv:1701.06656v1, Theorem 2.1, with the source terms as in its proof, Eqs. (2.36)–(2.40).
