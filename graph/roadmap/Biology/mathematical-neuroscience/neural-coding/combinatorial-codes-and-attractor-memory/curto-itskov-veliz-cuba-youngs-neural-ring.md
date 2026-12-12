# Curto-Itskov-Veliz-Cuba-Youngs neural ring and canonical form of the neural ideal

Each binary neural code determines a pseudo-monomial ideal, the neural ideal, whose elements correspond exactly to containments among receptive fields; its minimal pseudo-monomials form a unique canonical form that lists all receptive-field relationships.

Let $\mathcal C \subseteq \{0,1\}^n$ be a code on $n$ neurons, and for $v \in \{0,1\}^n$ let $\rho_v = \prod_{v_i = 1} x_i \prod_{v_j = 0} (1 - x_j) \in \mathbb{F}_2[x_1, \dots, x_n]$. The neural ideal is $J_{\mathcal C} = \langle \rho_v : v \notin \mathcal C \rangle$, the vanishing ideal of $\mathcal C$ is $I_{\mathcal C} = J_{\mathcal C} + \langle x_i^2 - x_i : 1 \le i \le n \rangle$, and the neural ring is $R_{\mathcal C} = \mathbb{F}_2[x]/I_{\mathcal C}$, the ring of $\mathbb{F}_2$-valued functions on $\mathcal C$. A pseudo-monomial is $x_\sigma \prod_{i \in \tau}(1 - x_i)$ with $\sigma \cap \tau = \emptyset$. Let $U_1, \dots, U_n \subseteq X$ be any realization of $\mathcal C$, with $U_\sigma = \bigcap_{i \in \sigma} U_i$ and $U_\emptyset = X$.

**Theorem (Curto, Itskov, Veliz-Cuba and Youngs, 2013).** Under the hypotheses above, the zero set of $I_{\mathcal C}$ in $\mathbb{F}_2^n$ is exactly $\mathcal C$, and for disjoint $\sigma, \tau \subseteq [n]$

$$
x_\sigma \prod_{i \in \tau} (1 - x_i) \in J_{\mathcal C} \iff U_\sigma \subseteq \bigcup_{i \in \tau} U_i ;
$$

moreover $J_{\mathcal C}$ has a unique canonical form $\mathrm{CF}(J_{\mathcal C})$, the set of its minimal pseudo-monomials under divisibility, which generates $J_{\mathcal C}$ and gives a minimal complete description of the receptive-field relationships of every realization.

## Depends on

None.

## Proof depends on

- [Neural codes and their realizations](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/neural-codes-and-their-realizations.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Neural ideal, neural ring and the variety of the ideal equal to the code.
2. Dictionary between pseudo-monomials in the ideal and set containments of receptive fields.
3. Existence, uniqueness and an algorithm for the canonical form.

## Sources

- [C. Curto, V. Itskov, A. Veliz-Cuba and N. Youngs, *The neural ring: an algebraic tool for analyzing the intrinsic structure of neural codes*, Bull. Math. Biol. 75 (2013), 1571-1611](https://doi.org/10.1007/s11538-013-9860-3)
