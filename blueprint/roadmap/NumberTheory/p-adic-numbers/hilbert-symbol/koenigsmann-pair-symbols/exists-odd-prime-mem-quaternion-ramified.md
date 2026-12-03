# Proposition 16(a) of Koenigsmann, in explicit form: $\mathbb{P}(p, q) \ne \emptyset$

Let
$p, q$ be nonzero rationals with $q > 0$, $p \equiv 1$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$
(`Rat.ModEightTwoAdic`), $\mathbb{P}(p) \subseteq \mathbb{P}^{[1]}(p)$ and
$\mathbb{P}(q) \subseteq \mathbb{P}^{[1]}(q) \cup \mathbb{P}^{[3]}(q)$ (the conditions of $\Phi_1$
and $\Phi_3$, with $\mathbb{P}(x)$ = `Rat.oddValuationPrimes x` and $\mathbb{P}^{[k]}(x)$ =
`Rat.oddValuationPrimesMod k x`), and $p = 2 x^2 (1 + j)$ with $x \in \mathbb{Q}$ and
$j \in \bigcap_{r \in \mathbb{P}^{[3]}(q)} r\,\mathbb{Z}_{(r)}$. Then some odd prime $\ell$ lies in
$\mathbb{P}(p, q) = \Delta_{-2p,q} \cap \Delta_{2p,q}$, that is, ramifies in both quaternion
algebras $H_{-2p,q}$ and $H_{2p,q}$.

This is Proposition 16(a) with the membership $(p, q) \in \Psi$ replaced by the explicit
consequences its proof uses; the definition of $\Psi$ (Corollary 15) is not yet formalized. The
source also has $p > 0$ (from $p \in \Phi_1$); the proof does not use it.

The proof: $(2p, q)_2 = -1$ (`padicHilbertSymbol.two_mul_left_of_rat_one_three`, with the
congruences in its form by `Rat.exists_odd_den_eq_add_eight_mul`); as $q > 0$, Hilbert reciprocity
gives an odd prime $\ell$ with $(2p, q)_\ell = -1$
(`Rat.exists_odd_prime_padicHilbertSymbol_eq_neg_one`); then $\ell \equiv 1, 3 \pmod 8$ and
$\ell \notin \mathbb{P}^{[3]}(q)$ (`Rat.mod_eight_of_padicHilbertSymbol_two_mul_eq_neg_one`), so
$(-1, q)_\ell = 1$ (`padicHilbertSymbol.neg_one_left_eq_one_of_rat`), and by bilinearity
(`padicHilbertSymbol.mul_left`) $(-2p, q)_\ell = (-1, q)_\ell (2p, q)_\ell = -1$. Both symbols
being $-1$ means $\ell \in \Delta_{-2p,q} \cap \Delta_{2p,q}$
(`Rat.mem_quaternionRamifiedPrimes_iff`).

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, <https://doi.org/10.4007/annals.2016.183.1.2>, read in the preprint arXiv:1011.3424v2, pp. 14–15, Proposition 16(a): "If $(p, q) \in \Psi$, then $\mathbb{P}(p, q) \ne \emptyset$", with $\mathbb{P}(p, q) := \Delta_{-2p,q} \cap \Delta_{2p,q}$ (p. 14), and its proof: "Since $p \equiv 1 \pmod{8\mathbb{Z}_{(2)}}$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$, we have, by Observation 5, $(2p, q)_2 = -1$. By Hilbert reciprocity, there must also be an odd prime $l$ such that $(2p, q)_l = -1$. By definition of $\Psi$ and, again, by Observation 5, this implies that $l \in \{1, 3\} + 8\mathbb{Z}_{(2)}$ and $l \notin \mathbb{P}^{[3]}(q)$. These two conditions imply $(-1, q)_l = 1$. Multiplying yields $(-2p, q)_l = -1$. Thus $l \in \mathbb{P}(p, q)$."
