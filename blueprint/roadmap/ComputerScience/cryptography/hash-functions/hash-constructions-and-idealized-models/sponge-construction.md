# Sponge construction

Let $r \ge 1$ and $c \ge 0$ be natural numbers, the *rate* and the *capacity*, put $b = r + c$, and let $f$ be a permutation of $\{0,1\}^b$. The *sponge* takes a list $P_1, \dots, P_\ell$ of $r$-bit blocks, with $\ell \ge 0$, and an output length $d \in \mathbb{N}$. Starting from the state $S = 0^b$, it *absorbs* the blocks in order, $S \leftarrow f(S \oplus (P_i \| 0^c))$ for $i = 1, \dots, \ell$: each block is XORed into the first $r$ bits of the state, the last $c$ bits are kept, and $f$ is applied. It then *squeezes* $d$ bits from the final state $S$: if $d \le r$, it outputs the first $d$ bits of $S$; otherwise it outputs the first $r$ bits of $S$ followed by the output of squeezing $d - r$ bits from $f(S)$.

## Remarks

A message is padded and cut into $r$-bit blocks before the sponge absorbs them. FIPS PUB 202 requires $0 < r < b$ and a padded message of positive length, so $c \ge 1$ and $\ell \ge 1$ there; the construction above also allows $c = 0$ and $\ell = 0$. SHA-3 and SHAKE are sponges over the Keccak-$p[1600, 24]$ permutation with domain-separating padding; an extendable-output function (XOF) allows arbitrary output length.

## Sources

- G. Bertoni, J. Daemen, M. Peeters and G. Van Assche, "On the Indifferentiability of the Sponge Construction", Advances in Cryptology (EUROCRYPT 2008), LNCS 4965, 2008.
- National Institute of Standards and Technology, "SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions", FIPS PUB 202, 2015, §4 (Fig. 7 and Algorithm 8, pp. 18–19); §5.2 and §§6.1–6.2 (p. 20).
