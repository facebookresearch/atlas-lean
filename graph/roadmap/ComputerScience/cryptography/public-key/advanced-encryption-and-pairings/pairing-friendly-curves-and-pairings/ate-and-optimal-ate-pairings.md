# Ate and optimal Ate pairings on ordinary elliptic curves

On an ordinary elliptic curve $E/\mathbb{F}_q$ of trace $t$ and embedding degree $k > 1$ with respect to a prime $r \mid \#E(\mathbb{F}_q)$, the Ate pairing evaluates a Miller loop of length $|t - 1|$ instead of $r$, and Vercauteren's optimal Ate pairing reduces the loop length to $O(r^{1/\varphi(k)})$.

Let $E/\mathbb{F}_q$ be an ordinary elliptic curve with Frobenius endomorphism $\pi_q$ of trace $t = q + 1 - \#E(\mathbb{F}_q)$, let $r$ be a prime dividing $\#E(\mathbb{F}_q)$ with $r \nmid q$, and let $k > 1$ be the embedding degree of $E$ with respect to $r$ (the multiplicative order of $q$ modulo $r$). Define the two Frobenius eigenspaces of $E[r]$:

$$
\mathbb{G}_1 = E[r] \cap \ker(\pi_q - [1]) = E(\mathbb{F}_q)[r], \qquad \mathbb{G}_2 = E[r] \cap \ker(\pi_q - [q]).
$$

1. **Ate pairing (Hess–Smart–Vercauteren):** Set $T = t - 1$, so $T \equiv q \pmod{r}$, and let $f_{T, Q}$ be the normalized Miller function of divisor $T(Q) - ([T]Q) - (T - 1)(O)$. Define $a_T : \mathbb{G}_2 \times \mathbb{G}_1 \to \mu_r \subset \mathbb{F}_{q^k}^\times$ by

$$
a_T(Q, P) = f_{T, Q}(P)^{(q^k - 1)/r}.
$$

Writing $N = \gcd(T^k - 1, q^k - 1)$ and $L = (T^k - 1)/N$, if $r \nmid L$ then $a_T$ is a **bilinear, non-degenerate pairing** related to the reduced Tate pairing $t_r$ by $a_T(Q, P)^L = t_r(Q, P)^{c}$ for an explicit exponent $c \not\equiv 0 \pmod{r}$.
2. **Optimal Ate pairing (Vercauteren):** Let $m = \sum_{i=0}^{\varphi(k)-1} c_i q^i \equiv 0 \pmod{r}$ be a short multiple of $r$ with $r^2 \nmid m$ obtained from a short vector $(c_0, \dots, c_{\varphi(k)-1})$ in the $q$-power lattice $\{(x_i) \in \mathbb{Z}^{\varphi(k)} : \sum x_i q^i \equiv 0 \pmod{r}\}$. By Minkowski's theorem, there exists a nonzero vector with $\max_i |c_i| \le r^{1/\varphi(k)}$, yielding a non-degenerate bilinear pairing on $\mathbb{G}_2 \times \mathbb{G}_1$ computable with Miller loop length $O(r^{1/\varphi(k)})$.

## Depends on

- [Tate–Lichtenbaum pairing](../pairing-computation/tate-lichtenbaum-pairing.md)
- [Embedding degree](../embedding-degree-and-pairing-attacks/embedding-degree.md)
- [Miller's algorithm](../pairing-computation/millers-algorithm.md)

## Proof depends on

- [Tate–Lichtenbaum pairing](../pairing-computation/tate-lichtenbaum-pairing.md)
- [Miller's algorithm](../pairing-computation/millers-algorithm.md)

## Expansion

Break down into: (1) decomposition $E[r] = \mathbb{G}_1 \oplus \mathbb{G}_2$ when $k > 1$ and $r \nmid (q - 1)$; (2) Frobenius action on Miller functions $f_{T, Q}(P)^q = f_{T, \pi_q(Q)}(\pi_q(P)) = f_{T, [q]Q}(P)$ for $P \in \mathbb{G}_1, Q \in \mathbb{G}_2$; (3) non-degeneracy criterion $r \nmid (T^k - 1)/\gcd(T^k - 1, q^k - 1)$ and lattice-based construction of the optimal Ate pairing.

## Sources

- F. Hess, N. P. Smart, and F. Vercauteren, "The Eta pairing revisited", *IEEE Transactions on Information Theory* **52** (2006), 4595–4602, [doi:10.1109/TIT.2006.881709](https://doi.org/10.1109/TIT.2006.881709), Theorem 1.
- F. Vercauteren, "Optimal pairings", *IEEE Transactions on Information Theory* **56** (2010), 455–461, [doi:10.1109/TIT.2009.2034881](https://doi.org/10.1109/TIT.2009.2034881), Theorem 1 and Theorem 4.
