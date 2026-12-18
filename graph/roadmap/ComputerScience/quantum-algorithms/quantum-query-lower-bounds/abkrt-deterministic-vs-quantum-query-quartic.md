# Aaronson–Ben-David–Kothari–Rao–Tal: $D(f) = O(Q(f)^4)$ for total Boolean functions

Using Huang's sensitivity theorem, Aaronson, Ben-David, Kothari, Rao and Tal proved that for every total Boolean function the deterministic query complexity is at most a constant times the fourth power of the bounded-error quantum query complexity, which is tight by the cheat-sheet separations.

**Theorem (Aaronson–Ben-David–Kothari–Rao–Tal, 2021).** For every total Boolean function $f : \{0,1\}^n \to \{0,1\}$, with $D(f)$ the deterministic query complexity, $Q(f)$ the bounded-error quantum query complexity, $\deg(f)$ the exact degree and $\widetilde{\deg}(f)$ the approximate degree (as real polynomials, with error $1/3$):

$$
D(f) = O\bigl(Q(f)^4\bigr), \qquad \deg(f) = O\bigl(\widetilde{\deg}(f)^2\bigr).
$$

Both bounds are tight up to polylogarithmic factors: there are total functions with $D(f) = \tilde\Omega(Q(f)^4)$ and with $\deg(f) = \Omega(\widetilde{\deg}(f)^2)$.

## Expansion

Let $\lambda(f)$ be the spectral sensitivity of $f$, the largest eigenvalue of the adjacency matrix of its sensitivity graph. Huang's proof of the sensitivity conjecture gives $\deg(f) \le \lambda(f)^2$, and the paper shows $\lambda(f) = O(\widetilde{\deg}(f))$ and $\lambda(f) = O(Q(f))$ (the latter through the adversary method). Hence $\deg(f) = O(\widetilde{\deg}(f)^2)$ and $\deg(f) = O(Q(f)^2)$. Combining Midrijanis' bound $D(f) \le \mathrm{bs}(f) \deg(f)$ with $\mathrm{bs}(f) = O(Q(f)^2)$ from the polynomial method yields $D(f) = O(Q(f)^4)$. The matching separations come from cheat-sheet constructions.

Key unstated prerequisites needed before this node is ready for formalization:

- Huang's sensitivity theorem in the form $\deg(f) \le \lambda(f)^2$ and the definition of spectral sensitivity.
- The bounds $\lambda(f) = O(Q(f))$, $\lambda(f) = O(\widetilde{\deg}(f))$ and $\mathrm{bs}(f) = O(Q(f)^2)$.
- Midrijanis' inequality $D(f) \le \mathrm{bs}(f)\deg(f)$, and cheat-sheet constructions for the matching separations.

## Depends on

- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Proof depends on

- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Sources

- S. Aaronson, S. Ben-David, R. Kothari, S. Rao and A. Tal, “Degree vs. approximate degree and Quantum implications of Huang’s sensitivity theorem”, *Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing* (2021), 1330–1342, [doi:10.1145/3406325.3451047](https://doi.org/10.1145/3406325.3451047) (main theorems, stated in Section 1).
