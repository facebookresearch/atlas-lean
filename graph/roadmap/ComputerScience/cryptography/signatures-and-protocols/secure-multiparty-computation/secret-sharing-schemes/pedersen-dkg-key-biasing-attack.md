# Key-biasing attack on Joint-Feldman (Pedersen) distributed key generation

In Joint-Feldman distributed key generation, a malicious party can send one bad share in round 1 and decide in the complaint round whether to reveal it or be disqualified, biasing the output public key away from uniform.

In *Joint-Feldman (Pedersen) DKG* among $n$ parties with threshold $t < n/2$ over a prime-order group $\mathbb{G}$ (order $q$, generator $g$), each party $P_i$ runs an independent instance of Feldman VSS with random secret $z_i \in \mathbb{F}_q$ and commitment $C_{i,0} = g^{z_i}$. Let $\mathrm{QUAL} \subseteq \{1, \dots, n\}$ be the set of non-disqualified dealers after the complaint round. The joint public key is $Y = \prod_{i \in \mathrm{QUAL}} C_{i,0}$ and party $P_j$'s secret share is $x_j = \sum_{i \in \mathrm{QUAL}} f_i(j) \bmod q$.

**Theorem (Gennaro–Jarecki–Krawczyk–Rabin).** Even against a single corrupted party in a synchronous broadcast network, Joint-Feldman DKG does *not* produce a uniformly distributed public key $Y \in \mathbb{G}$: by sending an invalid share to one honest party in round 1 (while choosing $C^* = g^{z^*}$ independently of the honest keys) and deciding in the complaint round whether to reveal the valid share (staying in $\mathrm{QUAL}$) or remain silent (getting disqualified), the adversary chooses between two candidate keys $H \cdot C^*$ and $H$. For any nearly balanced predicate $\Pi : \mathbb{G} \to \{0, 1\}$ (such as the least significant bit of $Y$'s encoding), a single corrupted party biases $\Pr[\Pi(Y) = 1]$ to approximately $3/4$ (exactly $3/4$ up to the predicate's imbalance in the odd-order group $\mathbb{G}$), and $c \le t$ corrupted parties choosing among $2^c$ disqualification subsets select among up to $2^c$ candidate keys (heuristically approaching $1 - 2^{-2^c}$ under independent predicate evaluations).

## Proof sketch

Let $H = \prod_{i \in \mathrm{Honest}} C_{i, 0}$ be the product of the honest dealers' commitments, which is uniformly random in $\mathbb{G}$ and observed by the corrupted dealer $P^*$ after round 1. Because $P^*$ intentionally sent one bad share in round 1, an honest party broadcasts a complaint against $P^*$ in round 2; $P^*$ evaluates $\Pi(H \cdot C^*)$ and $\Pi(H)$ and either answers the complaint honestly (yielding $Y = H \cdot C^*$) or refuses to answer (forcing disqualification so $Y = H$). When $C^*$ is uniform and independent of $H$, $\Pi(Y) = 0$ requires both $\Pi(H \cdot C^*) = 0$ and $\Pi(H) = 0$, occurring with probability close to $1/4$ (so $\Pr[\Pi(Y) = 1] \approx 3/4$). With $c$ corrupted parties each controlling inclusion of its own $C_j^*$, the adversary selects among $2^c$ subset products.

## Depends on

- [Feldman's verifiable secret sharing scheme](feldman-verifiable-secret-sharing.md)
- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)

## Proof depends on

- [Feldman's verifiable secret sharing scheme](feldman-verifiable-secret-sharing.md)

## Sources

- R. Gennaro, S. Jarecki, H. Krawczyk, and T. Rabin, "Secure Distributed Key Generation for Discrete-Log Based Cryptosystems", *Journal of Cryptology* 20(1), 2007, Section 3 ([DOI 10.1007/s00145-006-0347-3](https://doi.org/10.1007/s00145-006-0347-3)).
