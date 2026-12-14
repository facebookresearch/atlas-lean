# Jerrum–Sinclair rapid mixing of the monomer–dimer chain

Jerrum and Sinclair prove that the Markov chain on all matchings of a graph mixes in polynomial time, by bounding its conductance with canonical paths, and obtain a fully polynomial randomized approximation scheme for the monomer–dimer partition function, in particular for the number of matchings.

**Theorem (Jerrum and Sinclair, 1989).** Let $G = (V, E)$ be a finite simple graph with $n = |V|$ vertices, given by adjacency lists, let $m_k(G)$ be the number of matchings of $G$ with $k$ edges, and for a rational edge activity $\lambda > 0$ given in binary let

$$
Z_G(\lambda) = \sum_{k \ge 0} m_k(G)\, \lambda^k
$$

be the monomer–dimer partition function; put $\lambda' = \max(1, \lambda)$. There is a randomized algorithm that, given $G$, $\lambda$ and $\varepsilon \in (0, 1)$, outputs a number $Y$ with

$$
\Pr\big[(1 - \varepsilon)\, Z_G(\lambda) \le Y \le (1 + \varepsilon)\, Z_G(\lambda)\big] \ge \tfrac{3}{4}
$$

in time bounded by a polynomial in $n$, $\lambda'$, $\varepsilon^{-1}$ and the encoding length of $\lambda$ (if $E = \emptyset$ the algorithm outputs $Z_G(\lambda) = 1$ exactly). For $\lambda = 1$ this is a fully polynomial randomized approximation scheme for the total number of matchings of $G$. The key step is that the matchings chain, whose states are all matchings $M$ of $G$ and whose stationary distribution is proportional to $\lambda^{|M|}$, has conductance bounded below by the inverse of a polynomial in $|E|$ and $\lambda'$, so it mixes in time polynomial in $n$, $\lambda'$ and $\log \varepsilon^{-1}$.

## Expansion

The chain picks an edge $e = uv$ uniformly at random: if $e \in M$ it may delete $e$; if $u, v$ are both unmatched it may add $e$; if exactly one endpoint is matched by an edge $e'$ it may exchange $e'$ for $e$; moves are accepted with Metropolis probabilities and a holding probability makes the chain lazy, so it is reversible with stationary law $\pi(M) \propto \lambda^{|M|}$. For two matchings $I, F$ the symmetric difference $I \oplus F$ is a disjoint union of alternating paths and cycles; the canonical path from $I$ to $F$ unwinds these components in a fixed order using the three move types. An injective encoding of the paths through a given transition (by a matching close to $I \oplus F \oplus M$) bounds the flow through every transition, which bounds the conductance from below, and Cheeger's inequality turns that into a spectral gap and a polynomial mixing time.

For $E \ne \emptyset$, the estimator writes $Z_G(\lambda) = Z_G(\lambda_0) \prod_{i=1}^{r} Z_G(\lambda_i)/Z_G(\lambda_{i-1})$ over an increasing sequence $0 = \lambda_0 < \lambda_1 < \dots < \lambda_r = \lambda$ with $\lambda_1 = 1/|E|$, $\lambda_{i} \le (1 + 1/n)\lambda_{i-1}$ for $i \ge 2$ (with a final adjustment to hit $\lambda$), and $r$ polynomial in $n$ and $\log \lambda'$, and with $Z_G(\lambda_0) = Z_G(0) = 1$ exactly. Each reciprocal ratio $Z_G(\lambda_{i-1})/Z_G(\lambda_i)$ is the expectation of $(\lambda_{i-1}/\lambda_i)^{|M|}$ for $M$ drawn from the stationary law at the larger activity $\lambda_i$, with the convention $0^{0} = 1$, so the first factor is the probability $1/Z_G(\lambda_1)$ of the empty matching, which is at least $(1 + 1/|E|)^{-|E|} \ge 1/e$. All these estimators take values in $[0, 1]$ and have means bounded below by a constant, so their relative variance is bounded and polynomially many samples from the (approximately stationary) chain suffice for each factor.

Key unstated prerequisites needed before this node is ready for formalization:

- Conductance $\Phi$ of a reversible chain and Cheeger's inequality $1 - \lambda_1 \ge \Phi^2/2$ for the second eigenvalue, giving mixing time $O(\Phi^{-2}(\log \pi_{\min}^{-1} + \log \varepsilon^{-1}))$.
- Structure of $I \oplus F$ for two matchings as vertex-disjoint alternating paths and cycles, and the canonical-path unwinding order.
- The injective encoding lemma bounding the number of canonical paths through any transition.
- Telescoping-product estimation and the variance bound for each ratio estimator.

## Depends on

None.

## Proof depends on

- [Conductance of a set for a Markov kernel](../../../../Probability/markov-chains/canonical-paths-and-multicommodity-flow/cheeger-s-inequality-the-easy-direction/conductance.md)
- [Cheeger's inequality for reversible Markov chains, upper bound](../../../../Probability/markov-chains/canonical-paths-and-multicommodity-flow/le-one-sub-sq-div-two-of-eigenvector.md)
- [Mixing of a lazy reversible chain from its spectral gap](../../../../Probability/markov-chains/dirichlet-forms/is-mixed-at-of-le-spectral-gap.md)

## Sources

- M. Jerrum and A. Sinclair, "Approximating the Permanent", SIAM Journal on Computing 18(6) (1989), 1149–1178, [https://doi.org/10.1137/0218077](https://doi.org/10.1137/0218077) (Section 4: rapid mixing of the matchings (monomer–dimer) chain and the fully polynomial randomized approximation scheme for the monomer–dimer partition function).
