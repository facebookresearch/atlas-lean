# Concavity of quantum conditional entropy

For any finite ensemble $\{(p_x, \rho_{AB}^{(x)})\}$ of bipartite quantum states, the conditional von Neumann entropy $S(A|B)_\rho = S(\rho_{AB}) - S(\rho_B)$ is concave: $S(A|B)_{\sum_x p_x \rho_{AB}^{(x)}} \ge \sum_x p_x S(A|B)_{\rho_{AB}^{(x)}}$, equivalently the coherent information $-S(A|B)$ is convex in the state.

Let $\mathcal{H}_A, \mathcal{H}_B$ be positive finite-dimensional Hilbert spaces of dimensions $d_A, d_B \ge 1$, let $X$ be a finite nonempty index set with probability weights $p_x \ge 0$ ($\sum_{x \in X} p_x = 1$), and let $\rho_{AB}^{(x)}$ be density operators on $\mathcal{H}_A \otimes \mathcal{H}_B$ with average $\bar{\rho}_{AB} = \sum_{x \in X} p_x \rho_{AB}^{(x)}$. Writing von Neumann entropy in bits, $S(A|B)_\rho = S(\rho_{AB}) - S(\rho_B)$,

$$
S(A|B)_{\bar{\rho}} \ge \sum_{x \in X} p_x\, S(A|B)_{\rho^{(x)}}.
$$

Equivalently, $\rho_{AB} \mapsto S(A|B)_\rho$ is concave on the convex set of bipartite density operators, and the coherent information $\rho_{AB} \mapsto I(A \rangle B)_\rho = -S(A|B)_\rho$ is convex.

## Proof sketch

Express conditional entropy in terms of Umegaki relative entropy (in nats, scaled by $1/\ln 2$):

$$
S(A|B)_\rho = \log_2 d_A - \frac{1}{\ln 2}\, D\bigl(\rho_{AB} \,\|\, \tfrac{I_A}{d_A} \otimes \rho_B\bigr).
$$

Applying joint convexity of Umegaki relative entropy to the pairs $(\rho_{AB}^{(x)}, \frac{I_A}{d_A} \otimes \rho_B^{(x)})$ with weights $p_x$ gives $D(\bar{\rho}_{AB} \| \frac{I_A}{d_A} \otimes \bar{\rho}_B) \le \sum_x p_x D(\rho_{AB}^{(x)} \| \frac{I_A}{d_A} \otimes \rho_B^{(x)})$; negating and adding $\log_2 d_A$ yields concavity of $S(A|B)_\rho$. (Equivalently, concavity follows from strong subadditivity applied to the classical-quantum state $\sum_x p_x |x\rangle\langle x|_X \otimes \rho_{AB}^{(x)}$, which gives $S(A|BX) \le S(A|B)$.)

## Depends on

- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Joint convexity of quantum relative entropy for singular and unnormalized matrices](../../quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-joint-convexity-general.md)
- [Support inclusion and Umegaki relative entropy](../../quantum-states-distances-and-entropy/quantum-relative-entropy/umegaki-relative-entropy.md)

## Sources

- E. H. Lieb and M. B. Ruskai, *Proof of the strong subadditivity of quantum-mechanical entropy*, J. Math. Phys. 14 (1973), 1938–1941, Corollary 1'. <https://doi.org/10.1063/1.1666274>
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (10th anniversary ed.), Cambridge University Press, 2010, Theorem 11.17.
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Exercise 11.7.5. <https://doi.org/10.1017/9781316809976>
