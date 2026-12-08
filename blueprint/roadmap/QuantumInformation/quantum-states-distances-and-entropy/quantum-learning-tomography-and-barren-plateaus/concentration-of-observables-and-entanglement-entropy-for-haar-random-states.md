# Concentration of entanglement entropy for Haar-random states

The entanglement entropy of a Haar-random bipartite pure state is close to maximal with high probability.

Let $3 \le d_A \le d_B$, let $|\psi\rangle$ be a Haar-random unit vector in $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$, and write $S$ for the von Neumann entropy in bits.

(Hayden–Leung–Winter 2006, Theorem III.3) With $\beta = \frac{1}{\ln 2}\frac{d_A}{d_B}$ and $C_3 = (8\pi^2 \ln 2)^{-1}$, for every $\alpha > 0$,

$$
\Pr\Bigl[S\bigl(\operatorname{Tr}_B|\psi\rangle\langle\psi|\bigr) < \log_2 d_A - \alpha - \beta\Bigr] \le \exp\!\left(-\frac{(d_A d_B - 1)\, C_3\, \alpha^2}{(\log_2 d_A)^2}\right).
$$

## Proof sketch

The function $|\psi\rangle \mapsto S(\operatorname{Tr}_B|\psi\rangle\langle\psi|)$ is Lipschitz with constant at most $\sqrt{8}\log_2 d_A$; Lévy's lemma around the median, together with Page's lower bound $\mathbb{E}[S] \ge \log_2 d_A - \frac{1}{2}\beta$ relating the median to the mean, gives the bound.

## Depends on

- [Lévy's lemma concentration for Haar-random pure quantum states](levy-lemma-concentration-for-haar-random-states.md)
- [Von Neumann entropy and Holevo information](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Lévy's lemma concentration for Haar-random pure quantum states](levy-lemma-concentration-for-haar-random-states.md)
- [Page's average entanglement entropy](../page-average-entanglement-entropy.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- P. Hayden, D. W. Leung and A. Winter, *Aspects of generic entanglement*, Commun. Math. Phys. 265 (2006), 95–117, Theorem III.3. <https://doi.org/10.1007/s00220-006-1535-6>
