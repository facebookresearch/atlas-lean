# Lévy's lemma concentration for Haar-random pure quantum states

For any $L$-Lipschitz real function $f$ on the complex unit sphere $\mathbb{S}^{2d-1} \subset \mathbb{C}^d$ ($d \ge 2$) and a Haar-random pure state $|\psi\rangle \sim \mu_d$, values concentrate exponentially around the mean: $\Pr[|f(|\psi\rangle) - \mathbb{E} f| \ge \varepsilon] \le 2 \exp(-d \varepsilon^2 / (9\pi^3 L^2))$ (and $2\exp(-(d-1)\varepsilon^2 / L^2)$ around the median).

Let $\mathcal{H} = \mathbb{C}^d$ ($d \ge 2$), let $\mathbb{S}^{2d-1} = \{|\psi\rangle \in \mathbb{C}^d : \||\psi\rangle\| = 1\}$ be the unit sphere equipped with the Euclidean metric $\||\psi\rangle - |\phi\rangle\|_2$ and the unique $U(d)$-invariant Haar probability measure $\mu_d$. Call $f : \mathbb{S}^{2d-1} \to \mathbb{R}$ *$L$-Lipschitz* ($L > 0$) if $|f(|\psi\rangle) - f(|\phi\rangle)| \le L\,\||\psi\rangle - |\phi\rangle\|_2$ for all $|\psi\rangle, |\phi\rangle \in \mathbb{S}^{2d-1}$.

**(1) Lévy's concentration inequality on the complex unit sphere.** (Ledoux 2001, Proposition 2.2 and Theorem 2.3; Hayden–Leung–Winter 2006, Lemma III.1) For every $L$-Lipschitz function $f : \mathbb{S}^{2d-1} \to \mathbb{R}$ and every $\varepsilon > 0$,

$$
\Pr_{|\psi\rangle \sim \mu_d}\Bigl[\bigl|f(|\psi\rangle) - \mathbb{E}[f]\bigr| \ge \varepsilon\Bigr] \le 2 \exp\!\left(-\frac{d\,\varepsilon^2}{9\pi^3 L^2}\right),
$$

and around a median $M_f$ of $f$,

$$
\Pr_{|\psi\rangle \sim \mu_d}\Bigl[\bigl|f(|\psi\rangle) - M_f\bigr| \ge \varepsilon\Bigr] \le 2 \exp\!\left(-\frac{(d - 1)\,\varepsilon^2}{L^2}\right).
$$

**(2) Concentration of observable expectations and bipartite entanglement entropy.** For any nonzero Hermitian observable $O$ on $\mathbb{C}^d$, $f(|\psi\rangle) = \langle \psi | O | \psi \rangle$ is $2\|O\|$-Lipschitz with mean $\operatorname{Tr}(O)/d$, giving $\Pr[|\langle \psi | O | \psi \rangle - \operatorname{Tr}(O)/d| \ge \varepsilon] \le 2\exp(-d\varepsilon^2 / (36\pi^3 \|O\|^2))$. On a bipartite system $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ with $3 \le d_A \le d_B$, the reduced-state von Neumann entropy $S(\operatorname{Tr}_B|\psi\rangle\langle\psi|)$ (in bits) has Lipschitz constant $L \le \sqrt{8}\log_2 d_A$ and satisfies the Hayden–Leung–Winter tail bound (Theorem III.3): for every $\alpha > 0$,

$$
\Pr_{|\psi\rangle \sim \mu_{d_A d_B}}\!\left[S\bigl(\operatorname{Tr}_B|\psi\rangle\langle\psi|\bigr) < \log_2 d_A - \frac{d_A}{d_B \ln 2} - \alpha\right] \le \exp\!\left(-\frac{(d_A d_B - 1)\, c\,\alpha^2}{(\log_2 d_A)^2}\right)
$$

for an explicit absolute constant $c = (8\pi^2 \ln 2)^{-1}$ (showing that typical high-dimensional pure states are nearly maximally entangled).

## Proof sketch

By the spherical isoperimetric inequality on $\mathbb{S}^{k-1}$ ($k = 2d \ge 4$, Ledoux 2001, Theorem 2.3), among measurable sets $A \subset \mathbb{S}^{k-1}$ of measure $1/2$, a hemisphere minimizes the measure of its geodesic $\delta$-neighborhood $A_\delta$, whose complement has measure at most $\exp(-(k-2)\delta^2/2) = \exp(-(d-1)\delta^2)$ (yielding the median inequality upon noting Euclidean distance $\||\psi\rangle - |\phi\rangle\|_2 = 2\sin(\theta/2) \le \theta$ is bounded by geodesic distance $\theta$). Integrating the tail converts median deviation to mean deviation with the constant $9\pi^3$ (Hayden–Leung–Winter 2006, Lemma III.1). For $f(|\psi\rangle) = \langle \psi | O | \psi \rangle$, Cauchy–Schwarz gives $|\langle \psi | O | \psi \rangle - \langle \phi | O | \phi \rangle| \le 2\|O\|\||\psi\rangle - |\phi\rangle\|_2$. For bipartite entropy, the Lipschitz bound $L \le \sqrt{8}\log_2 d_A$ combined with Page's lower bound on $\mathbb{E}[S(\rho_A)]$ yields Theorem III.3.

## Depends on

- [Haar-random states and t-copy indistinguishability](../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/pseudorandom-quantum-states-and-unitaries/haar-random-states.md)
- [Von Neumann entropy and Holevo information](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Page's average entanglement entropy](../page-average-entanglement-entropy.md)
- [Haar-random states and t-copy indistinguishability](../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/pseudorandom-quantum-states-and-unitaries/haar-random-states.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs 89, American Mathematical Society, 2001, Chapter 2, Proposition 2.2 and Theorem 2.3. <https://doi.org/10.1090/surv/089>
- P. Hayden, D. W. Leung and A. Winter, *Aspects of generic entanglement*, Commun. Math. Phys. 265 (2006), 95–117, Lemma III.1 and Theorem III.3. <https://doi.org/10.1007/s00220-006-1535-6>
