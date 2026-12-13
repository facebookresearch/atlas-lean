# Palamidessi's theorem: mixed-choice $\pi$-calculus is strictly more expressive than the asynchronous $\pi$-calculus

No uniform, reasonable encoding can translate the synchronous $\pi$-calculus with mixed input/output guarded choice into the asynchronous (or separate-choice) $\pi$-calculus, because symmetric leader election in a ring is solvable with mixed choice but impossible without it.

**Theorem (Palamidessi, 1997/2003, Theorems 4.2 and 5.1, Remark 6.1).** Let $\pi$ denote the synchronous $\pi$-calculus with mixed guarded choice (allowing summations combining input and output prefixes), and let $\pi_s$ (respectively $\pi_a \subseteq \pi_s$) denote the separate-choice $\pi$-calculus (where no summation mixes input and output guards; $\pi_a$ is the asynchronous subcalculus with no output continuations and no output guards in summations). An encoding $\llbracket \cdot \rrbracket : \pi \to \pi_s$ is *uniform* if:

1. (**Homomorphic on parallel composition**) $\llbracket P \mid Q \rrbracket = \llbracket P \rrbracket \mid \llbracket Q \rrbracket$;
2. (**Name-permutation equivariant**) $\llbracket \sigma(P) \rrbracket = \sigma(\llbracket P \rrbracket)$ for every permutation (bijective renaming) $\sigma$ of channel names.

An encoding is *reasonable* if it preserves *observables* in maximal computations: a process $P$ admits a maximal computation exhibiting a visible output on a designated observable channel $o$ if and only if $\llbracket P \rrbracket$ does.

For a network $P = P_1 \mid \cdots \mid P_k$ ($k \ge 2$), its *communication hypergraph* $H(P)$ has vertices $\{1, \dots, k\}$ and one hyperedge per free channel name $x$ containing all indices $i$ with $x \in \mathrm{fn}(P_i)$. A network $P$ is *symmetric* under a permutation $\sigma$ of $\{1, \dots, k\}$ if there is a channel-name automorphism $\hat{\sigma}$ of $H(P)$ inducing $\sigma$ on vertices such that $\hat{\sigma}(P_i) = P_{\sigma(i)}$ (up to $\alpha$-equivalence) for all $i$. A network is an *electoral system* (solves leader election) if in every maximal computation, the processes eventually announce a single common leader identity $i \in \{1, \dots, k\}$ via visible outputs on the designated channel $o$ and never announce two distinct leaders.

1. (**Impossibility in $\pi_s$ and $\pi_a$**) No network $P = P_1 \mid \cdots \mid P_k$ in $\pi_s$ (and hence none in $\pi_a$) whose communication hypergraph admits a non-identity *well-balanced* automorphism $\sigma$ (all orbits of $\sigma$ have the same size $> 1$) under which $P$ is symmetric can be an electoral system.
2. (**Solvability in $\pi$ and separation**) Symmetric electoral systems with a well-balanced automorphism (for example, symmetric rings of size $k \ge 2$) exist in the mixed-choice $\pi$-calculus $\pi$. Consequently, there exists no uniform, reasonable encoding from $\pi$ into $\pi_s$ or into $\pi_a$.

## Depends on

- [Processes of the π-calculus](the-calculus-syntax-substitution-structural-cong/proc.md)
- [Reduction relation of the π-calculus](the-calculus-syntax-substitution-structural-cong/step.md)

## Proof depends on

None.

## Expansion

Define the separate-choice $\pi_s$ and asynchronous $\pi_a$ subcalculi (restricting the syntax of [$\\pi$-calculus processes](the-calculus-syntax-substitution-structural-cong/proc.md)), communication hypergraphs, well-balanced hypergraph automorphisms, symmetric networks, electoral systems, and uniform reasonable encodings. Prove: (1) in $\pi_s$ (and hence $\pi_a$), any symmetric network $P$ with a well-balanced automorphism $\sigma$ admits an infinite or deadlocked *symmetric maximal computation* (extending any finite symmetric trace round-by-round by executing matching actions across each orbit of $\sigma$ without breaking symmetry, since input-only and output-only summations cannot simultaneously synchronize and resolve contention across symmetric partners), so $P$ cannot elect a unique leader (Theorems 4.2 and 5.1); (2) exhibit a symmetric $k$-process ring electoral system in mixed-choice $\pi$ (Theorem 6.2); and (3) show that any uniform encoding preserves symmetry and well-balanced automorphisms, ruling out a uniform reasonable encoding $\pi \to \pi_s$ or $\pi \to \pi_a$.

## Sources

- C. Palamidessi, "Comparing the expressive power of the synchronous and asynchronous $\pi$-calculi", *Mathematical Structures in Computer Science* 13(5) (2003), 685–719, Sections 4–7 (conference version: *POPL 1997*, 256–265).
