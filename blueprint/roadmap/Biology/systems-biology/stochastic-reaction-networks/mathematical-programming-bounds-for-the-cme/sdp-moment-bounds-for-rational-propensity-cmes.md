# Semidefinite-programming bounds on stationary moments of the chemical master equation

Consider a stochastic reaction network with $n$ species and $m$ reactions with source and product complexes $\mathrm{src}_j, \mathrm{prod}_j \in \mathbb{N}^n$, net stoichiometric vectors $v_j = \mathrm{prod}_j - \mathrm{src}_j$ and propensities $a_j \ge 0$ that vanish unless the reactants are present ($a_j(x) = 0$ unless $\mathrm{src}_j \le x$), on a state space $\mathcal{S} \subseteq \mathbb{N}^n$ that is closed under firing a reaction with nonzero propensity ($x \in \mathcal{S}$ and $a_j(x) \ne 0$ imply $x + v_j \in \mathcal{S}$). The rate matrix is $q(x,y) = \sum_j a_j(x)(1_{x+v_j}(y) - 1_x(y))$, and a stationary solution of the chemical master equation (CME) is a probability distribution $\pi$ on $\mathcal{S}$ with $\pi Q = 0$; let $\mathcal{P}$ be the set of them. Assume rational propensities $a_j = b_j/s$ on $\mathcal{S}$ with polynomials $b_j$ of degree $\le d_b$ and a common denominator $s > 0$ on $\mathcal{S}$ of degree $\le d_s$. For multi-indices $\beta$ define the rational moments $z_\beta = \langle x^\beta/s\rangle_\pi$ and the polynomials $g_\alpha(x) = s(x)\,Qx^\alpha = \sum_j b_j(x)\big((x+v_j)^\alpha - x^\alpha\big)$ with coefficient vectors $\mathbf{g}_\alpha$.

**Finite moments.** For an order $d \ge d_s$, a stationary solution $\pi \in \mathcal{P}$ has finite rational moments $z_\beta$ for $|\beta| \le d+1$. The source's Assumption 1 asks this of every $\pi \in \mathcal{P}$; the theorem below needs it only for the solution it bounds.

**Spectrahedra.** For an order $d$, let

$$\mathcal{E}^d = \Big\{ y : y^T\mathbf{g}_\alpha = 0\ (|\alpha| \le d - d_b + 1),\ \ y^T\mathbf{s} = 1,\ \ M_d^i(y) \succeq 0\ (i = 0, 1, \dots, n)\Big\},$$

where $\mathbf{s}$ is the coefficient vector of $s$, $[M_d^0(y)]_{\alpha\beta} = y_{\alpha+\beta}$ for $|\alpha|, |\beta| \le \lfloor d/2 \rfloor$ is the moment matrix and $[M_d^i(y)]_{\alpha\beta} = y_{\alpha+\beta+e_i}$ for $|\alpha|, |\beta| \le \lfloor (d-1)/2 \rfloor$ are the localizing matrices.

**Theorem (Corollary 6, monotone moment bounds).** Let $f$ be a polynomial of degree at most $d_f$, with $d_s \le d_f \le d$ and coefficient vector $\mathbf{f}$, and let $L_f^{d'} = \inf\{\mathbf{f}^Ty : y \in \mathcal{E}^{d'}\}$ and $U_f^{d'} = \sup\{\mathbf{f}^Ty : y \in \mathcal{E}^{d'}\}$ (semidefinite programs). Then for every $\pi \in \mathcal{P}$ with finite rational moments $z_\beta$ for $|\beta| \le d+1$

$$L_f^{d_f} \le L_f^{d_f+1} \le \dots \le L_f^{d} \le \Big\langle \frac{f}{s}\Big\rangle_\pi \le U_f^{d} \le \dots \le U_f^{d_f+1} \le U_f^{d_f} .$$

The bounds tighten as the order grows; they hold for every stationary solution with these finite moments, including networks with several. They rest on the outer approximation $z \in \mathcal{E}^d$ of Lemmas 3 and 5.

## Expansion

Stationarity means $\langle Qh\rangle_\pi = 0$ for test functions $h$ whose generator image is $\pi$-integrable; with $h = x^\alpha$, finiteness of rational moments up to order $d+1$ justifies the exchange of sums (Fubini), and multiplying through by $s$ gives linear equations in $z$. Positivity of $\pi$ on $\mathbb{N}^n$ gives $\langle f^2/s\rangle_\pi \ge 0$ and $\langle x_i f^2/s\rangle_\pi \ge 0$ for every polynomial $f$, i.e. positive semidefinite moment and localizing matrices, and normalization gives $y^T\mathbf{s} = 1$. Since $M_d^i$ is a principal submatrix of $M_{d+1}^i$ and $\mathcal{E}^{d+1}$ contains all constraints of $\mathcal{E}^d$, the feasible sets shrink with $d$, which gives monotonicity.

## Sources

- Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona, "Bounding the stationary distributions of the chemical master equation via mathematical programming", The Journal of Chemical Physics 151 (2019), 034109, <https://doi.org/10.1063/1.5100670>; numbering as in arXiv:1702.05468v4: Assumption 1, Lemmas 3 and 5, Corollary 6.
