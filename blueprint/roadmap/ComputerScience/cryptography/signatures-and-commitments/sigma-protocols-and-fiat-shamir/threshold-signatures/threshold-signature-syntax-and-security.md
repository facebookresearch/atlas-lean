# Threshold signature schemes and the TS-UF unforgeability hierarchy

A $(t, n)$-threshold signature scheme distributes a signing key among $n$ signers so that any $t$ signers produce a standard signature while no coalition of $c < t$ corrupted signers can forge under the TS-UF-0 through TS-UF-4 hierarchy.

Let $1 \le t \le n$ be integers. A *$(t, n)$-threshold signature scheme* $\mathsf{TS}$ consists of:

- A key-generation procedure $\mathsf{KeyGen}(1^\lambda, t, n)$ (trusted dealer or interactive DKG) outputting a group public key $pk$, public verification shares $(vk_1, \dots, vk_n)$, and private signing shares $(sk_1, \dots, sk_n)$;
- A partial-signing protocol $\mathsf{Sign}$ (single-round or two-round with preprocessing tokens) executed by a subset $S \subseteq \{1, \dots, n\}$ of size $|S| \ge t$ on message $m$, producing partial signatures $\{\sigma_i\}_{i \in S}$; the leader sends each signer in $S$ a leader request $\mathrm{lr} = (m, S, (\mathrm{pp}_i)_{i \in S})$, which carries the message, the signer set and, for echo schemes, the preprocessing tokens; and an aggregation algorithm $\mathsf{Combine}(pk, m, \{\sigma_i\}_{i \in S}) \to \sigma$;
- A standard deterministic verification algorithm $\mathsf{Verify}(pk, m, \sigma) \in \{0, 1\}$.

The scheme satisfies *correctness* if honest execution by any subset $S$ with $|S| \ge t$ outputs a signature accepted by $\mathsf{Verify}(pk, m, \sigma)$. Against a static adversary corrupting a subset $C \subset \{1, \dots, n\}$ of size $c = |C| \le t - 1$ and making concurrent partial-signing queries, Bellare–Crites–Komlo–Maller–Tessaro–Zhu (2022) order unforgeability into five static-corruption levels

$$
\mathrm{TS\text{-}UF\text{-}0} \leftarrow \mathrm{TS\text{-}UF\text{-}1} \leftarrow \mathrm{TS\text{-}UF\text{-}2} \leftarrow \mathrm{TS\text{-}UF\text{-}3} \leftarrow \mathrm{TS\text{-}UF\text{-}4}
$$

according to when a forgery $(m^*, \sigma^*)$ is declared trivial:

- **TS-UF-0**: at least one honest signer issued a partial signature on $m^*$;
- **TS-UF-1**: at least $t - c$ honest signers issued partial signatures on $m^*$ (equivalent to TS-UF-0 when $c = t - 1$);
- **TS-UF-2**: a single leader request $\mathrm{lr}$ for $m^*$ was answered by at least $t - c$ honest signers;
- **TS-UF-3** (echo schemes): there exists a leader request $\mathrm{lr}$ for $m^*$ such that every honest signer $i$ in $\mathrm{lr}$'s signer set either answered $\mathrm{lr}$ or the preprocessing token $\mathrm{pp}_i$ associated with $i$ in $\mathrm{lr}$ was maliciously generated, and at least $t - c$ honest signers answered $\mathrm{lr}$;
- **TS-UF-4**: a request $\mathrm{lr}$ for $m^*$ was answered by all honest signers in $\mathrm{lr}$'s signer set.

Strong unforgeability variants $\mathrm{TS\text{-}SUF\text{-}2/3/4}$ additionally allow forging a fresh signature on a previously signed message.

## Depends on

- [Signature schemes and (strong) unforgeability in the random oracle model](../random-oracle-signatures/rom-signature-unforgeability.md)
- [Shamir threshold secret sharing](../../../zero-knowledge-snarks-and-mpc/secure-multiparty-computation/secret-sharing-schemes/shamir-secret-sharing.md)

## Proof depends on

- [Signature schemes and (strong) unforgeability in the random oracle model](../random-oracle-signatures/rom-signature-unforgeability.md)
- [Shamir threshold secret sharing](../../../zero-knowledge-snarks-and-mpc/secure-multiparty-computation/secret-sharing-schemes/shamir-secret-sharing.md)

## Sources

- A. Boldyreva, "Threshold Signatures, Multisignatures and Blind Signatures Based on the Gap-Diffie-Hellman-Group Signature Scheme", *PKC 2003*, LNCS 2567, Section 2 ([DOI 10.1007/3-540-36288-6_3](https://doi.org/10.1007/3-540-36288-6_3)).
- M. Bellare, E. Crites, C. Komlo, M. Maller, S. Tessaro, and C. Zhu, "Better than Advertised Security for Non-Interactive Threshold Signatures", *CRYPTO 2022*, Sections 3.1–3.2 ([IACR CryptoDB 32268](https://iacr.org/cryptodb/data/paper.php?pubkey=32268)).
