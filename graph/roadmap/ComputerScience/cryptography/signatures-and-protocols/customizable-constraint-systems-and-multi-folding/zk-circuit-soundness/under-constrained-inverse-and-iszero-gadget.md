# Soundness of multiplicative inverse versus under-constrained division and IsZero gadgets

Over a prime field $\mathbb{F}_p$, the single constraint $y \cdot x = 1$ soundly enforces $x \neq 0$, whereas omitting $d \cdot y = 1$ in division $q \cdot d = n$ or omitting $\mathrm{out} \cdot x = 0$ in the conditional inverse gadget $\mathrm{out} = 1 - y \cdot x$ produces under-constrained circuits.

Let $\mathbb{F}_p$ be a prime field ($p \ge 2$). Compare three fundamental inverse-based circuit gadgets:

**Theorem.**

1. **Soundness and completeness of the nonzero-check gadget:** The constraint $y \cdot x = 1$ with input $x \in \mathbb{F}_p$ and witness $y \in \mathbb{F}_p$ satisfies $\exists y \in \mathbb{F}_p,\ y \cdot x = 1 \iff x \neq 0$, and for every $x \neq 0$ the witness $y = x^{-1}$ is unique. Thus $y \cdot x = 1$ is complete, sound, and strongly deterministic for $x \neq 0$.
2. **Under-constrained division without a nonzero check:** Constraining a quotient output $q$ solely by $q \cdot d = n$ without adjoining a separate nonzero check $y \cdot d = 1$ is under-constrained at $d = 0, n = 0$: **every** $q \in \mathbb{F}_p$ satisfies $q \cdot 0 = 0$, breaking output determinism and soundness for any specification forbidding division by zero.
3. **Under-constrained `IsZero` conditional-inverse gadget:** The standard zero-test gadget for $S_{\mathrm{IsZero}} = \{(x, \mathbf{1}_{x = 0}) : x \in \mathbb{F}_p\}$ uses two constraints with auxiliary witness $y$:

$$
\mathrm{out} = 1 - y \cdot x, \qquad \mathrm{out} \cdot x = 0.
$$

Together, these two constraints are complete, sound, and output-deterministic for $S_{\mathrm{IsZero}}$ (though not strongly witness-deterministic at $x = 0$, where $y$ is arbitrary). However, **omitting** $\mathrm{out} \cdot x = 0$ (leaving only $\mathrm{out} = 1 - y \cdot x$) makes the gadget unsound: for every $x \neq 0$, the malicious witness $(y, \mathrm{out}) = (0, 1)$ satisfies $1 - 0 \cdot x = 1$, falsely certifying $x = 0$.

## Depends on

- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)
- [Determinism plus completeness implies functional circuit soundness](under-constrained-vs-over-constrained-witness-separation.md)

## Proof depends on

- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)
- [Determinism plus completeness implies functional circuit soundness](under-constrained-vs-over-constrained-witness-separation.md)

## Sources

- S. Pailoor et al., "Automated Detection of Under-Constrained Circuits in Zero-Knowledge Proofs", *Proc. ACM Program. Lang.* 7 (PLDI), Article 168, 2023, Sections 2 and 5 ([DOI 10.1145/3591282](https://doi.org/10.1145/3591282)).
- S. Chaliasos et al., "SoK: What Don't We Know? Understanding Security Vulnerabilities in SNARKs", *USENIX Security Symposium 2024*, Section 4.1 ([USENIX Security 2024](https://www.usenix.org/conference/usenixsecurity24/presentation/chaliasos)).
