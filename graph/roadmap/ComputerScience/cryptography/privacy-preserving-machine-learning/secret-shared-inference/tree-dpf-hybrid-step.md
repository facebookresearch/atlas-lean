# Replacing one tree DPF correction word by a uniform word

Use the two-party tree DPF with security parameter $\lambda\ge 1$, polynomial-time generator $G:\{0,1\}^\lambda\to\{0,1\}^{2(\lambda+1)}$ and polynomial-time seed conversion $C$ into a finite abelian group $\mathbb G$. Take polynomial-size point function descriptions, so the input length $n\ge 1$ and $\log_2|\mathbb G|$ are polynomially bounded in $\lambda$. Fix a party $b\in\{0,1\}$, a target $\alpha\in\{0,1\}^n$ and a value $\beta\in\mathbb G$.

For $0\le h\le n$, let $H_h$ be the distribution of a single key formed as follows:

1. Choose a uniform root seed for $b$ and set its control bit to $b$. Choose the first $h$ words independently and uniformly from $\{0,1\}^{\lambda+2}$, independently of the root. Follow $\alpha$ for party $b$ through these levels using the evaluation update.
2. At depth $h$, give party $1-b$ a fresh independent uniform $\lambda$-bit seed and the complement of party $b$'s control bit.
3. Run key generation from these two labels for levels $h+1$ through $n$ and compute the final group correction. Output the root seed of $b$ and all $n+1$ words.

Thus $H_0$ is the honest marginal. In $H_n$ only the group correction remains to be computed after the fresh seed is drawn.

Fix polynomials bounding $n$ and the bit length of the encoding of $\mathbb G$ (the orders of its cyclic factors in binary) in terms of $\lambda$. There is a polynomial $p$, depending only on these bounds and on the running times of $G$, $C$ and the group operations, such that, for each $1\le j\le n$ and each nonuniform distinguisher $A$ taking time $T'$, there is a randomized nonuniform distinguisher $B$ taking time at most $T'+p(\lambda)$ with

$$
\mathrm{Adv}_A(H_{j-1},H_j)
=\mathrm{Adv}_B(G(U_\lambda),U_{2(\lambda+1)}).
$$

Here $U_r$ is uniform on $r$ bits and advantage is the absolute difference of acceptance probabilities given $1^\lambda$ and one sample, taken also over the coins of $B$. The reduction may hardwire $(j,b,\alpha,\beta)$. The equality is for this randomized $B$. For a generator advantage bound $\varepsilon_{\mathrm{PRG}}$ stated for deterministic circuits of size $T$, fixing the coins of $B$ to a value at which its advantage is at least the average gives a deterministic circuit of size at most $T'+p(\lambda)$, so $\mathrm{Adv}_A(H_{j-1},H_j)\le\varepsilon_{\mathrm{PRG}}$ for each adjacent pair at $T'\le T-p(\lambda)$, and $<\varepsilon_{\mathrm{PRG}}$ under a strict bound.

## Depends on

- [Function secret sharing and distributed point functions](function-secret-sharing.md)
- [Asymptotic PRG security relative to a class of distinguishers](../../symmetric-key/pseudorandom-generators/prgsecure.md)
- [Converting a tree DPF seed to a group element](tree-dpf-group-conversion.md)
- [Key generation for the two-party tree DPF](tree-dpf-key-generation.md)
- [Single-input evaluation for the two-party tree DPF](tree-dpf-evaluation.md)
- [Security against adversaries with advice (nonuniform security)](../../security-games/computational-indistinguishability-of-ensembles/security-against-adversaries-with-advice.md)
- [Distinguishing advantage](../../security-games/games-and-advantages/advantage.md)
- [PRG advantage](../../symmetric-key/pseudorandom-generators/prg-advantage.md)

## Proof depends on

- [Group one-time pad ciphertexts are uniform](../../symmetric-key/one-time-pad-over-a-finite-group/group-otp-ciphertext-dist-eq-uniform.md)
- [The group one-time pad is perfectly secret](../../symmetric-key/one-time-pad-over-a-finite-group/group-otp-perfectly-secret.md)
- [Coin fixing: some fixed coins achieve at least the average success](../../security-games/probabilistic-oracle-programs/coin-fixing-lemma.md)

## Sources

- Elette Boyle, Niv Gilboa and Yuval Ishai, *Function Secret Sharing: Improvements and Extensions*, [authors' full version, 7 May 2020](https://tzin.bgu.ac.il/~gilboan/publications/FSS-CCS-full.pdf) (version read), §2, pp. 5–6 (description size and security), §3.2.2, p. 11 (hybrids indexed by the number of random words, Claims 3.5 and 3.7), Figure 2, p. 12 (word format and label update), proof of Claim 3.7, pp. 13–14 (equal advantages and time overhead). ACM CCS 2016, DOI 10.1145/2976749.2978429 (not read; unverified).
