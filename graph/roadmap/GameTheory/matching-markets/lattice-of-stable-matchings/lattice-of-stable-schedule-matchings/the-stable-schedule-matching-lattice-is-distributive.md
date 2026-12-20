# The stable schedule matching lattice is distributive

In a market of [stable schedule matchings](../../many-to-many-stability/stable-schedule-matchings.md) whose choice functions are all [size monotone](size-monotone-choice-functions.md), the [lattice of stable matchings](stable-schedule-matchings-form-a-lattice.md) is distributive. This holds both with the join $\curlyvee_F$ and the meet $\curlywedge_F$ and with $\curlyvee_W$ and $\curlywedge_W$.

## Depends on

- [Stable schedule matchings form a lattice](stable-schedule-matchings-form-a-lattice.md)

## Proof depends on

- [Stable schedule matchings are complementary](stable-schedule-matchings-are-complementary.md)
- [Firm joins of stable schedule matchings equal worker meets](firm-joins-of-stable-schedule-matchings-equal-worker-meets.md)
- [A lattice is distributive exactly when it has no sublattice $M_3$ or $N_5$](../../../../Order/lattices-boolean-algebras/lattices-sublattices-and-lattice-homomorphisms/a-lattice-is-distributive-exactly-when-it-has-no-sublattice-m3-or-n5.md)

*Cancellation.* Let $X, X', X''$ be stable with $X \curlyvee_F X' = X \curlyvee_F X''$ and $X \curlywedge_F X' = X \curlywedge_F X''$. By complementarity, applied to $X, X'$ and to $X, X''$:

$$X \vee X' = (X \curlyvee_F X') \vee (X \curlywedge_F X') = X \vee X'', \qquad X \wedge X' = X \wedge X''.$$

At each entry $fw$, $\max$ and $\min$ of $x(fw)$ with $x'(fw)$ and with $x''(fw)$ agree. Their sums give $x(fw) + x'(fw) = x(fw) + x''(fw)$, so $X' = X''$. Hence the cancellation law holds for $\curlyvee_F, \curlywedge_F$.

*Distributivity.* If the lattice were not distributive, by [Birkhoff's characterization](../../../../Order/lattices-boolean-algebras/lattices-sublattices-and-lattice-homomorphisms/a-lattice-is-distributive-exactly-when-it-has-no-sublattice-m3-or-n5.md) it would have a sublattice $\{0, a, b, c, 1\}$ isomorphic to $M_3$ or to $N_5$, with the operations $\curlyvee_F, \curlywedge_F$. In $M_3$, $a \curlyvee_F b = a \curlyvee_F c$ and $a \curlywedge_F b = a \curlywedge_F c$ although $b \ne c$. In $N_5$, $c \curlyvee_F a = c \curlyvee_F b$ and $c \curlywedge_F a = c \curlywedge_F b$ although $a \ne b$. Either contradicts cancellation.

*Workers.* By [lattice polarity](firm-joins-of-stable-schedule-matchings-equal-worker-meets.md), $\curlyvee_W = \curlywedge_F$ and $\curlywedge_W = \curlyvee_F$ on stable matchings. The cancellation law is symmetric in join and meet, so it holds for $\curlyvee_W, \curlywedge_W$ too.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.4, Theorem 8 (distributivity) and its proof, which derives cancellation and then uses the fact, attributed there to Birkhoff, that a cancellative lattice is distributive; this page reaches distributivity from cancellation through Birkhoff's characterization; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
