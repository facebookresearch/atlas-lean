# Concentration of observables and entanglement entropy for Haar-random states

Expectations of a fixed observable in a Haar-random pure state concentrate around $\operatorname{Tr}(O)/d$, and the entanglement entropy of a Haar-random bipartite pure state is close to maximal with high probability.

Let $\mathcal{H} = \mathbb{C}^d$ ($d \ge 2$), let $\mathbb{S}^{2d-1} = \{|\psi\rangle \in \mathbb{C}^d : \||\psi\rangle\| = 1\}$ be the unit sphere equipped with the Euclidean metric $\||\psi\rangle - |\phi\rangle\|_2$ and the unique $U(d)$-invariant Haar probability measure $\mu_d$. Call $f : \mathbb{S}^{2d-1} \to \mathbb{R}$ *$L$-Lipschitz* ($L > 0$) if $|f(|\psi\rangle) - f(|\phi\rangle)| \le L\,\||\psi\rangle - |\phi\rangle\|_2$ for all $|\psi\rangle, |\phi\rangle \in \mathbb{S}^{2d-1}$.

For any nonzero Hermitian observable $O$ on $\mathbb{C}^d$, $f(|\psi\rangle) = \langle \psi | O | \psi \rangle$ is $2\|O\|$-Lipschitz with mean $\operatorname{Tr}(O)/d$, giving $\Pr[|\langle \psi | O | \psi \rangle - \operatorname{Tr}(O)/d| \ge \varepsilon] \le 2\exp(-d\varepsilon^2 / (18\pi^3 \ln 2\, \|O\|^2))$ by Lévy's lemma. On a bipartite system $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ with $3 \le d_A \le d_B$, the reduced-state von Neumann entropy $S(\operatorname{Tr}_B|\psi\rangle\langle\psi|)$ (in bits) has Lipschitz constant $L \le \sqrt{8}\log_2 d_A$ and satisfies the Hayden–Leung–Winter tail bound (Theorem III.3): for every $\alpha > 0$,

$$
\Pr_{|\psi\rangle \sim \mu_{d_A d_B}}\!\left[S\bigl(\operatorname{Tr}_B|\psi\rangle\langle\psi|\bigr) < \log_2 d_A - \frac{d_A}{d_B \ln 2} - \alpha\right] \le \exp\!\left(-\frac{(d_A d_B - 1)\, c\,\alpha^2}{(\log_2 d_A)^2}\right)
$$

for an explicit absolute constant $c = (8\pi^2 \ln 2)^{-1}$ (showing that typical high-dimensional pure states are nearly maximally entangled).

## Proof sketch

For $f(|\psi\rangle) = \langle \psi | O | \psi \rangle, Cauchy–Schwarz gives $|\langle \psi | O | \psi \rangle - \langle \phi | O | \phi \rangle| \le 2\|O\|\||\psi\rangle - |\phi\rangle\|_2$. For bipartite entropy, the Lipschitz bound $L \le \sqrt{8}\log_2 d_A$ combined with Page's lower bound on $\mathbb{E}[S(\rho_A)]$ yields Theorem III.3.

## Depends on

- [Lévy's lemma concentration for Haar-random pure quantum states](levy-lemma-concentration-for-haar-random-states.md)
- [Von Neumann entropy and Holevo information](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Lévy's lemma concentration for Haar-random pure quantum states](levy-lemma-concentration-for-haar-random-states.md)
- [Page's average entanglement entropy](../page-average-entanglement-entropy.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- P. Hayden, D. W. Leung and A. Winter, *Aspects of generic entanglement*, Commun. Math. Phys. 265 (2006), 95–117, Lemma III.1 and Theorem III.3. <https://doi.org/10.1007/s00220-006-1535-6>
