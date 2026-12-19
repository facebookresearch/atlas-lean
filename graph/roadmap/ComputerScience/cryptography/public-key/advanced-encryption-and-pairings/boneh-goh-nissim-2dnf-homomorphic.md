# Boneh–Goh–Nissim encryption for 2-DNF formulas

Boneh, Goh and Nissim built a public-key encryption scheme in composite-order bilinear groups that supports unlimited additions and one multiplication on encrypted values, enough to evaluate quadratic polynomials on small plaintexts and, with a final zero test, 2-DNF formulas.

**Theorem (Boneh–Goh–Nissim, 2005).** Let $\mathcal{G}$, on security parameter $\tau$, output $(q_1, q_2, G, G_1, e)$ with $q_1, q_2$ distinct $\tau$-bit primes, $G$ and $G_1$ cyclic of order $N = q_1 q_2$, and $e : G \times G \to G_1$ a non-degenerate bilinear map. The subgroup decision assumption states that, given $(N, G, G_1, e)$ but not the factorization, a uniform element of $G$ is computationally indistinguishable from a uniform element of the subgroup of order $q_1$. The scheme publishes $(N, G, G_1, e, g, h)$ with $g$ a generator of $G$ and $h = u^{q_2}$ for a uniform generator $u$, so $h$ generates the order-$q_1$ subgroup, and keeps $q_1$ secret. Fix a message bound $T$, polynomial in $\tau$; since $q_2 \ge 2^{\tau-1}$, $T < q_2$ for all large $\tau$. A message $m \in \{0, 1, \dots, T\}$ is encrypted as $C = g^m h^r$ for uniform $r \in \mathbb{Z}_N$; decryption computes $C^{q_1} = (g^{q_1})^m$, where $g^{q_1}$ has order $q_2$, and recovers $m \bmod q_2$, which equals $m$ because $m \le T < q_2$, as a discrete logarithm to base $g^{q_1}$ in time $O(\sqrt T)$.

(a) The scheme is semantically secure under the subgroup decision assumption.

(b) $C_1 C_2 h^{r'}$ is a fresh-looking encryption of $m_1 + m_2 \bmod N$, and $e(C_1, C_2)\, e(g, h)^{r'}$ is an encryption of $m_1 m_2 \bmod N$ in the group $G_1$ under the generator $e(g,g)$ and the order-$q_1$ element $e(g,h)$, after which further additions in $G_1$ remain possible. Consequently, from encryptions of $x_1, \dots, x_v \in \{0, \dots, T\}$ one obtains an encryption of $P(x_1, \dots, x_v) \bmod N$ for any quadratic polynomial $P$ with integer coefficients, and decryption returns $P(x) \bmod q_2$, which equals the integer $P(x)$ whenever $0 \le P(x) \le T$.

(c) 2-DNF formulas. For a 2-DNF $\varphi = \bigvee_{i=1}^{c} (\ell_{i,1} \wedge \ell_{i,2})$ over Boolean variables, where each literal is $x_j$ or $1 - x_j$, the arithmetized sum $S(x) = \sum_{i=1}^{c} \ell_{i,1}\ell_{i,2}$ counts the satisfied clauses, so $0 \le S(x) \le c$. If $c \le T$, the evaluator obtains an encryption of $S(x)$ from encryptions of the bits $x_j$, and the decryptor learns $\varphi(x) = [S(x) \ne 0]$ by a zero test on the decrypted value. The sum itself is not the Boolean value of $\varphi$ when several clauses are satisfied.

## Expansion

Semantic security: under subgroup decision, $h$ can be replaced by a uniform element $h'$ of $G$. A uniform element of $G$ fails to be a generator with probability at most $1/q_1 + 1/q_2$, which is negligible; if $h'$ is a generator, then $h'^r$ is uniform in $G$ and $C$ is independent of $m$. Decryption works because raising to $q_1$ kills the order-$q_1$ component $h^r$. The additive homomorphism is immediate from the group law. The multiplicative step uses bilinearity: $e(g^{m_1} h^{r_1}, g^{m_2} h^{r_2}) = e(g,g)^{m_1 m_2}$ times terms in the order-$q_1$ subgroup of $G_1$, since $e(h, h)$ and $e(g, h)$ have order dividing $q_1$. All exponent arithmetic is modulo $N$, and decryption sees it modulo $q_2$. So the plaintext bound must cover every value whose decryption is needed: the final $P(x)$, or the clause count $S(x) \le c$ for 2-DNF. It is needed both to avoid wraparound and because decryption solves a discrete logarithm in a range of size $T$.

Key unstated prerequisites needed before this node is ready for formalization:

- Composite-order bilinear groups and the subgroup decision assumption (no graph node currently states it).
- Semantic security of public-key encryption and re-randomization of ciphertexts.
- Discrete logarithms in an interval by baby-step giant-step in time $O(\sqrt T)$.
- Arithmetization of 2-DNF formulas and the zero test on the decrypted clause count.

## Depends on

- [Homomorphic encryption: correctness and compactness](../homomorphic-encryption/homomorphic-encryption-correctness-and.md)

## Proof depends on

- [Public-key eavesdropping experiment](../../security-games/generic-security-games/pub-cpa-game.md)

## Sources

- D. Boneh, E.-J. Goh and K. Nissim, "Evaluating 2-DNF formulas on ciphertexts", Theory of Cryptography – TCC 2005, LNCS 3378, 325–341, [https://doi.org/10.1007/978-3-540-30576-7_18](https://doi.org/10.1007/978-3-540-30576-7_18) (§3, the encryption scheme and its semantic-security theorem under subgroup decision; §4, the homomorphic properties and the evaluation of 2-DNF formulas with a final zero test).
