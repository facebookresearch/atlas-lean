# Round-by-round soundness of multi-round Fiat–Shamir transcripts

If a $\mu$-round public-coin interactive proof has round-by-round soundness error $\varepsilon_{\mathrm{rbr}}$, then its strong Fiat–Shamir compilation in the random oracle model has soundness error at most $(Q + \mu) \varepsilon_{\mathrm{rbr}}$ against every $Q$-query prover.

Let $\Pi = (P, V)$ be a $\mu$-round public-coin interactive proof (or IOP) for a language $L$. A deterministic *state function* $\mathrm{State}$ assigns to every partial transcript $\tau = (x, a_1, r_1, \dots, a_i, r_i)$ ($0 \le i \le \mu$) a Boolean predicate $\mathrm{State}(\tau) \in \{\mathrm{doomed}, \mathrm{alive}\}$ satisfying:

1. For every false instance $x \notin L$, the empty transcript is doomed: $\mathrm{State}(x) = \mathrm{doomed}$.
2. For every doomed partial transcript $\tau$ of length $i < \mu$ and every prover next message $a_{i+1}$, over a uniform random challenge $r_{i+1} \in \mathcal{C}_{i+1}$,

$$
\Pr_{r_{i+1}}\bigl[\mathrm{State}(\tau, a_{i+1}, r_{i+1}) = \mathrm{alive}\bigr] \le \varepsilon_{\mathrm{rbr}}.
$$

3. Every complete doomed transcript is rejected by $V$.

**Theorem (Canetti–Chen–Holmgren–Lombardi–Rothblum–Rothblum–Wichs, 2019).** If $\Pi$ has round-by-round soundness error $\varepsilon_{\mathrm{rbr}}$, then the strong Fiat–Shamir non-interactive proof $\Pi_{\mathrm{FS}}$ in the random oracle model has soundness error at most

$$
(Q + \mu) \varepsilon_{\mathrm{rbr}}
$$

against any adversary making at most $Q$ queries to $H$ (avoiding the exponential $Q^\mu$ rewinding loss of naive forking analyses on $\mu$-round protocols; when $Q$ counts both prover and verifier oracle queries, the bound reads $Q \varepsilon_{\mathrm{rbr}}$). In the IOP setting, the analogous state-restoration soundness framework of Ben-Sasson–Chiesa–Spooner (2016) similarly controls non-interactive soundness linearly in the query budget.

## Proof sketch

Every accepting proof for $x \notin L$ begins at the doomed empty transcript $\tau_0 = (x)$ and ends at an alive complete transcript $\tau_\mu$ (since doomed full transcripts are rejected). Therefore, along the chain of prefixes $\tau_0, \tau_1, \dots, \tau_\mu$ of any forged proof, there must be at least one transition index $i \in \{1, \dots, \mu\}$ where $\tau_{i-1}$ is doomed and $(\tau_{i-1}, a_i, H(\mathrm{dom}, \mathrm{vk}, x, a_1, \dots, a_i))$ is alive. Because the strong Fiat–Shamir transcript binds the full prefix $(x, a_1, \dots, a_i)$, each random-oracle query fixes a unique $(\tau_{i-1}, a_i)$ before its uniform answer $r_i$ is sampled, flipping a doomed state to alive with probability at most $\varepsilon_{\mathrm{rbr}}$. The adversary makes at most $Q$ oracle queries and the verifier evaluates $H$ on at most $\mu$ unqueried round prefixes during verification, so a union bound over all at most $Q + \mu$ distinct oracle evaluations yields total forgery probability at most $(Q + \mu) \varepsilon_{\mathrm{rbr}}$.

## Depends on

- [Algebraic Fiat–Shamir transcript model for multi-round proof systems](fiat-shamir-transcript-algebraic-soundness.md)
- [Sigma protocols are round-by-round sound public-coin interactive proofs](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/sigma-protocols-round-by-round-sound.md)
- [Soundness and straight-line knowledge soundness of the BCS transform](../../zero-knowledge-and-arguments/interactive-oracle-proofs/bcs-soundness.md)

## Proof depends on

- [Algebraic Fiat–Shamir transcript model for multi-round proof systems](fiat-shamir-transcript-algebraic-soundness.md)
- [Sigma protocols are round-by-round sound public-coin interactive proofs](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/sigma-protocols-round-by-round-sound.md)

## Sources

- R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, and D. Wichs, "Fiat–Shamir: From Practice to Theory", *STOC 2019*, ACM, 2019, Section 5 ([DOI 10.1145/3313276.3316380](https://doi.org/10.1145/3313276.3316380)).
- E. Ben-Sasson, A. Chiesa, and N. Spooner, "Interactive Oracle Proofs", *TCC 2016-B*, LNCS 9986, Springer, 2016, Section 4 (state-restoration soundness for IOPs) ([DOI 10.1007/978-3-662-53644-5_2](https://doi.org/10.1007/978-3-662-53644-5_2)).
