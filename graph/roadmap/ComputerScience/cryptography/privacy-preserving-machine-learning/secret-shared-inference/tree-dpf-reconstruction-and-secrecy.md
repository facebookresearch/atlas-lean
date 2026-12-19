# Reconstruction and single-key secrecy for the two-party tree DPF

The scheme $(\mathrm{Gen}^{\bullet},\mathrm{Eval}^{\bullet})$ of Boyle, Gilboa and Ishai is an additive two-party DPF. Precisely, let $\lambda\ge 1$, $n\ge 1$, and let $\mathbb G$ be a finite abelian group given as a product of cyclic groups. Use polynomial-time maps

$$
G:\{0,1\}^\lambda\to\{0,1\}^{2(\lambda+1)},\qquad
C=\mathrm{Convert}_{\mathbb G}:\{0,1\}^\lambda\to\mathbb G.
$$

For security, assume that on a uniform seed each map's output is indistinguishable from uniform on its own codomain against nonuniform polynomial-size circuits. In particular the comparison for $C$ is with a uniform **group element**.

For $\alpha\in\{0,1\}^n$ and $\beta\in\mathbb G$, write $(K_0,K_1)$ for the generated keys. Then both of the following hold:

- **Correctness.** For every $x\in\{0,1\}^n$, with probability one over key generation,

    $$
    \mathrm{Eval}^{\bullet}(0,K_0,x)+\mathrm{Eval}^{\bullet}(1,K_1,x)=f_{\alpha,\beta}(x).
    $$

- **Secrecy.** Under the security assumption above, for each $b\in\{0,1\}$ there is a probabilistic polynomial-time simulator given only $1^\lambda$ and the leakage $(1^n,\mathbb G)$. For every sequence of polynomial-size point function descriptions, its output and $K_b$ are computationally indistinguishable against nonuniform distinguishers. In particular $n$ and $\log_2|\mathbb G|$ are polynomially bounded in $\lambda$. As in §2, pp. 4–5, the group is given by the orders of its cyclic factors in binary, and one simulator serves all such encodings.

## Depends on

- [Function secret sharing and distributed point functions](function-secret-sharing.md)
- [Key generation for the two-party tree DPF](tree-dpf-key-generation.md)
- [Single-input evaluation for the two-party tree DPF](tree-dpf-evaluation.md)
- [Converting a tree DPF seed to a group element](tree-dpf-group-conversion.md)
- [Asymptotic PRG security relative to a class of distinguishers](../../symmetric-key/pseudorandom-generators/prgsecure.md)
- [Pseudorandomness relative to a class of distinguishers](../../symmetric-key/pseudorandom-generators/prgindistinguishable.md)
- [Distinguishing advantage](../../security-games/games-and-advantages/advantage.md)
- [Security against adversaries with advice (nonuniform security)](../../security-games/computational-indistinguishability-of-ensembles/security-against-adversaries-with-advice.md)
- [Computational indistinguishability of distribution ensembles](../../security-games/computational-indistinguishability-of-ensembles/computational-indistinguishability-of-ensembles.md)
- [Probabilistic polynomial-time Turing machines](../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)

## Proof depends on

- [Label invariant along tree DPF paths](tree-dpf-label-invariant.md)
- [Replacing one tree DPF correction word by a uniform word](tree-dpf-hybrid-step.md)
- [Group one-time pad ciphertexts are uniform](../../symmetric-key/one-time-pad-over-a-finite-group/group-otp-ciphertext-dist-eq-uniform.md)
- [Hybrid argument](../../security-games/games-and-advantages/advantage-le-sum.md)
- [Products of negligible advantages with polynomially bounded real sequences](../../security-games/closure-properties-of-negligible-functions/mul-of-poly-bound.md)

## Expansion

- Complete the reconstruction argument for arbitrary $\beta$ using the signed final group correction, both at the target and off it.
- Starting from $H_n$ of the tree hybrids, keep the visible leaf label determined by the root and the first $n$ words, and replace only the conversion of the hidden fresh seed by a uniform group element.
- Establish Claim 3.8's advantage bound $<\varepsilon_{\mathrm{Convert}}$ for time $T'\le T-p'(\lambda)$ with polynomial overhead $p'$ under the corresponding strict bound for conversion at budget $T$.
- Combine the tree steps and this last step to obtain efficient single-key simulation via Claim 3.6's endpoint: an independent uniform root seed, $n$ independent uniform words of $\lambda+2$ bits and an independent uniform group element.
- Keep this endpoint, a comparison distribution with an exact uniform group element, separate from the simulator. A fair-bit machine with a worst-case polynomial time bound cannot sample an exact uniform element when $|\mathbb G|$ is not a power of two. State the machine model and justify the sampling step in it, either with an output within negligible statistical distance of the endpoint or with a running-time tail as in [Efficient exact sampler on a polynomial input envelope](../../security-games/fair-bit-sampling-with-a-running-time-tail/efficient.md), uniformly over the encodings above.
- Separately justify a conversion meeting both the pseudorandomness assumption and the call budget in [Key length and generator calls for the two-party tree DPF](tree-dpf-cost.md), including sufficient stretch for negligible reduction bias when the group order is not a power of two.

## Sources

- Elette Boyle, Niv Gilboa and Yuval Ishai, *Function Secret Sharing: Improvements and Extensions*, [authors' full version, 7 May 2020](https://tzin.bgu.ac.il/~gilboan/publications/FSS-CCS-full.pdf) (version read), §2, pp. 4–6, Definitions 2.1–2.3 (group, correctness and secrecy), §3.2.2, Theorem 3.3 and Figure 1, pp. 9–10 (target construction), Claims 3.5–3.8, pp. 11–14 (hybrids and nonuniform reductions), Figure 3, p. 16 (conversion). ACM CCS 2016, DOI 10.1145/2976749.2978429 (not read; unverified).
