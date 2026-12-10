
# The stationary moment generating function

Let $(S_t, J_t)$ be a stationary [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md) satisfying Assumption 1. Then for every $z \in \mathcal I_-$, the matrix $I - A(z)$ is invertible, and

$$\bigl(\mathbb E[S_t^z\, \mathbf 1(J_t = 1)], \dots, \mathbb E[S_t^z\, \mathbf 1(J_t = N)]\bigr) = r\, \varpi^\top \bigl(I - A(z)\bigr)^{-1},$$

so that $\mathbb E[S_t^z] = r\, \varpi^\top (I - A(z))^{-1} \mathbf 1$.

## Depends on

- [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md)

## Proof depends on

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the stationarity equation for the distribution functions $F_n(s) = \mathbb P(S_t \le s, J_t = n)$, obtained from the transition kernel by conditioning on $(S_t, J_t)$: the mass reaching $(s', n')$ without reset comes from growth by $G_{n n'}$, and the mass reset to $1$ in type $n'$ is $r\, \varpi_{n'}$ (proof obligation);
- its transform: integrating $s^z$ against both sides, and using $\mathbb E[G_{n n'}^z] = \psi_{n n'}(z)$ and the independence of $G_{n n'}$ from the past, gives $L(z) = L(z)\, A(z) + r\, \varpi^\top$ for the row vector $L(z)$ of the moments $\mathbb E[S_t^z\, \mathbf 1(J_t = n)]$, as an identity in $[0, \infty]$ for every $z \in \mathcal I$; for $z \in \mathcal I_-$ the moments are shown to be finite, for instance by decomposing the stationary process by the time since the last reset (proof obligation);
- for $z \in \mathcal I_-$, $\rho(A(z)) < 1$, so $1$ is not an eigenvalue of $A(z)$ and $I - A(z)$ is invertible; multiplying on the right by $(I - A(z))^{-1}$ gives the formula (proof obligation).

## Sources
- B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven by Markov multiplicative processes", *Econometrica* 90(4):1811–1833, 2022, <https://doi.org/10.3982/ECTA17984> (version read: the typeset journal article): Section 4, Proposition 4 (p. 1817), and Lemma 2 with (16)–(18) in Appendix A (pp. 1825–1826). The single-type case is proved on [the single-type page](the-single-type-process-is-a-geometric-product.md).
