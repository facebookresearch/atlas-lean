# General secure multiparty computation from any linear secret-sharing scheme

Cramer, Damgård and Maurer showed how to obtain general secure multiparty computation from any linear secret sharing scheme for the relevant adversary structure, with complexity polynomial in the size of the scheme.

**Theorem (Cramer–Damgård–Maurer, 2000).** Let $P$ be a set of $n$ parties and $\mathcal{A}$ an adversary structure, a family of subsets of $P$ closed under taking subsets, listing the coalitions the adversary may corrupt; call $\mathcal{A}$ $Q2$ if no two sets of $\mathcal{A}$ cover $P$ and $Q3$ if no three do. Let $\Gamma = \{B \subseteq P : B \notin \mathcal{A}\}$ be the corresponding access structure, and let $M$ be a linear secret sharing scheme (monotone span program) over a finite field $\mathbb{F}$ that realizes $\Gamma$, so that the sets of $\Gamma$ can reconstruct and those of $\mathcal{A}$ learn nothing. Call $M$ multiplicative if the products of the shares of two secrets determine the product of the secrets by a linear combination over all parties, and strongly multiplicative if this holds for the parties outside every single set of $\mathcal{A}$. Then, for arithmetic circuits over $\mathbb{F}$ and with communication and computation polynomial in the size of $M$ and of the circuit: (a) if $\mathcal{A}$ is $Q2$, any such $M$ can be efficiently transformed into a multiplicative scheme for the same $\Gamma$ of at most twice the size, which yields perfectly secure computation against a passive (semi-honest) adversary corrupting any set in $\mathcal{A}$, over secure point-to-point channels; (b) if $\mathcal{A}$ is $Q2$ and a broadcast channel is available, any such $M$ yields statistically secure computation, with error probability negligible in a security parameter, against an active adversary corrupting any set in $\mathcal{A}$; (c) if $\mathcal{A}$ is $Q3$ and $M$ is itself strongly multiplicative, it yields perfectly secure computation against an active adversary corrupting any set in $\mathcal{A}$, over secure point-to-point channels. For (c) the paper does not give an efficient transformation of an arbitrary scheme into a strongly multiplicative one.

## Expansion

Inputs are shared with $M$; linear gates are computed locally by linearity. A multiplication gate is computed by having every party multiply its two shares locally and re-share the result; multiplicativity means the product is a fixed linear combination of these local products, so the new shares are obtained by linear combination. Part (a) builds a multiplicative scheme by combining $M$ with a scheme for the dual access structure. Active security in (b) uses verifiable secret sharing and information checking built from the linear scheme with broadcast, at a negligible error; in (c), strong multiplicativity allows reconstruction of products even when a set in $\mathcal{A}$ withholds or corrupts its values, with error correction via the $Q3$ condition, giving perfect security.

Key unstated prerequisites needed before this node is ready for formalization:

- Monotone span programs, linear secret sharing for general access structures, and the $Q2$ and $Q3$ conditions.
- Multiplicative and strongly multiplicative linear secret sharing, and the doubling construction via the dual access structure.
- Ideal-versus-real security for passive and active adversaries, perfect and statistical, with and without broadcast.

## Depends on

- [Monotone span programs and linear secret sharing](../secret-sharing-schemes/monotone-span-programs.md)

## Proof depends on

- [Monotone span programs and linear secret sharing](../secret-sharing-schemes/monotone-span-programs.md)
- [Perfect active security of the BGW protocol for t < n/3](bgw-malicious-security-theorem.md)

## Sources

- R. Cramer, I. Damgård and U. Maurer, "General Secure Multi-party Computation from any Linear Secret-Sharing Scheme", Advances in Cryptology – EUROCRYPT 2000, LNCS 1807, 316–334, [https://doi.org/10.1007/3-540-45539-6_22](https://doi.org/10.1007/3-540-45539-6_22) (the main theorems for passive, active-with-broadcast and perfect active security, and the multiplicative-transformation theorem).
