# Boneh–Boyen short signatures and the strong Diffie–Hellman assumption

Boneh and Boyen gave short signatures, consisting of one group element and one field element, that are strongly unforgeable under adaptive chosen-message attack without random oracles, assuming the Strong Diffie–Hellman assumption.

**Theorem (Boneh–Boyen, 2008).** Let $G_1, G_2, G_T$ be groups of prime order $p$ with generators $g_1, g_2$ and a non-degenerate bilinear map $e : G_1 \times G_2 \to G_T$. For an integer $q \ge 1$, the $q$-SDH problem asks, given $(g_1, g_1^x, g_1^{x^2}, \dots, g_1^{x^q}, g_2, g_2^x)$ for uniformly random $x \in \mathbb{Z}_p^*$, to output a pair $(c, g_1^{1/(x + c)})$ with $c \in \mathbb{Z}_p \setminus \{-x\}$; it is $(t', \varepsilon')$-hard if no algorithm running in time $t'$ succeeds with probability $\varepsilon'$. Key generation picks $x, y \in \mathbb{Z}_p^*$ uniformly and publishes $u = g_2^x$ and $v = g_2^y$. To sign $m \in \mathbb{Z}_p$, pick $r \in \mathbb{Z}_p \setminus \{-(x + m)/y\}$ uniformly and output $(\sigma, r)$ with $\sigma = g_1^{1/(x + m + y r)}$; verification accepts $(\sigma, r)$ on $m$ if $e(\sigma, u \cdot g_2^m \cdot v^r) = e(g_1, g_2)$. If $q$-SDH is $(t', \varepsilon')$-hard, then the scheme is $(t, q_S, \varepsilon)$-secure against strong existential forgery under adaptive chosen-message attacks for every $q_S < q$, provided $t \le t' - \Theta(q^2 T)$ and $\varepsilon \ge 2 \varepsilon' + q_S/p$, where $T$ is the time of one exponentiation. In the generic bilinear group model, every algorithm making at most $t$ group and pairing operations solves $q$-SDH with probability at most $O((t + q)^2 q/p)$.

## Expansion

The proof first analyzes the weak scheme $\sigma = g_1^{1/(x + m)}$ under attacks where the $q_S$ messages are chosen before the public key is seen: given an SDH instance, the simulator sets $g_1' = g_1^{\prod_j (x + m_j)}$, computed from the powers $g_1^{x^i}$, so that each $g_1'^{1/(x + m_j)}$ is computable, and a forgery on a new message yields, after polynomial division, a solution $(c, g_1^{1/(x+c)})$. The full scheme handles adaptive queries because the randomizer $r$ lets the simulator program $x + m + y r$ to equal values prepared in advance; the factor $2$ comes from guessing which of two forgery types the adversary produces, and $q_S/p$ bounds the probability that some prepared value collides. The generic bound follows from the Schwartz–Zippel lemma applied to the polynomials in $x$ that a generic algorithm can form.

Key unstated prerequisites needed before this node is ready for formalization:

- Asymmetric bilinear groups and the $q$-SDH assumption with its exact input tuple.
- Strong existential unforgeability under adaptive chosen-message attacks, and the weak-message-attack variant.
- The generic bilinear group model and the Schwartz–Zippel lemma.

## Depends on

- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)

## Proof depends on

- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)

## Sources

- D. Boneh and X. Boyen, "Short Signatures Without Random Oracles and the SDH Assumption in Bilinear Groups", J. Cryptology 21(2) (2008), 149–177, [https://doi.org/10.1007/s00145-007-9005-7](https://doi.org/10.1007/s00145-007-9005-7) (the security theorem for the full scheme against adaptive chosen-message attacks, and the generic-group lower bound for SDH).
