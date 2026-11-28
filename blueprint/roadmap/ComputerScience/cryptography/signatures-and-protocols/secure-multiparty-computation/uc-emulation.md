# UC emulation

Fix two protocols $\pi$ and $\phi$ that can be run behind the same external interface. In the UC experiment the environment $E$ supplies inputs to the main parties of a protocol session, receives their outputs, interacts with the adversary, and produces the observable output. The adversary interacts with the protocol through its backdoor interface. A protocol specifies code, not a list of all machine instances that must exist in advance. During execution a permitted write to an absent instance can invoke it; existing instances retain their state between activations. Thus, for example, a multi-session functionality can start a sub-session when its identifier is first used. An execution need not use any fresh sub-session.

**General relation.** Write $X_{\pi,E,A}(k,z)$ for the law of the output of $E$ in the execution of $\pi$ with adversary $A$, on security parameter $k$ and auxiliary input $z$, over the machines' random choices. Protocol $\pi$ *UC-emulates* $\phi$ if for every admissible real adversary $A$ there is a single admissible simulator $S$ such that for every admissible environment $E$ the two ensembles

$$
\{X_{\pi,E,A}(k,z)\}_{k,z} \quad\text{and}\quad \{X_{\phi,E,S}(k,z)\}_{k,z}
$$

are indistinguishable in the specified sense. Both experiments use the **same environment and the same indices**. The witness may depend on $A$ and the two protocols, not on $E$, $k$ or $z$. To *UC-realize* an ideal functionality $\mathcal F$ is to UC-emulate its ideal protocol: the ideal parties relay inputs and outputs between callers and $\mathcal F$. The comparison is of environment outputs, not of internal transcripts.

In Canetti's computational formulation (Definitions 7–9 in the edition below), the protocols are subroutine-respecting and probabilistic polynomial-time (PPT), $A$ and $S$ are PPT, and $E$ ranges over balanced PPT environments. In particular, the environment supplies at least as much cumulative input import to the adversary as to the other parties combined. Import is a resource carried by inputs; the interactive time bound accounts for the import received and passed on. With binary outputs, indistinguishability means that, for each such $E$ and each inverse power of $k$, the absolute difference of probabilities of output 1 is eventually smaller than that power, uniformly over inputs of each prescribed polynomial import bound in $k$. With general output strings one instead tests the output ensembles by PPT distinguishers. In the statistical variant $A$ and $E$ may be computationally unbounded, $S$ is allowed time polynomial in the complexity of $A$, and the output laws must have negligible statistical distance; in the perfect variant they must agree exactly. A fixed numerical simulation overhead is not part of the general computational definition.

## Static systems (UC4SS)

In Canetti's static-system presentation (UC4SS), the set of machines is fixed, not their order of activation. Fix two compatible protocols $\pi$ and $\phi$ with the same external interface. The environment $E$ (identity 0) calls the main parties and the intermediary $A$ (identity 1). The intermediary and the protocol machines communicate on backdoor ports. An external identity of the protocol is an identity absent from it that has a subroutine in it; in the execution these external caller identities translate to 0.

An execution starts with $E$ active on input $z$. The active machine can write a message to a permitted destination identity and port. The recipient then becomes active and learns both the message and the sender's identity (translated when applicable). Only $E$ may choose the apparent source identity that its recipient learns. If a non-environment machine yields without sending, control returns to $E$; if $E$ yields without sending, the execution ends. Assume the compared experiments terminate and hence have probability laws. The observable is **the bit in the environment's output register**, not a transcript. Write $X_{\pi,E,A}(k,z)$ for its law over the random choices of all machines, on security parameter $k$ and auxiliary bit string $z$, and $p_{\pi,E,A}(k,z)$ for its probability of true.

For the uniform-code convention, $k$ is supplied in unary and a machine is one probabilistic program across all $k$, not a new advice string or circuit chosen at each $k$. Its time bound counts its own steps across **all** activations and coin outcomes. It is polynomial if some fixed power of $k$ bounds that time for all sufficiently large $k$. Allow $z$ to be any finite bit string on a read-only input tape of $E$: the clock is in $k$, not in $k+|z|$, and reading the whole string is not a unit operation. The tutorial describes polynomially bounded families; uniform code and this input-access convention specify which version is meant here.

**Qualitative emulation.** For every fixed polynomial-time $A$ there exists a fixed polynomial-time simulator $S$ such that, for every fixed polynomial-time $E$ and every positive integer $c$, there is a threshold $K\ge 1$ with

$$
\forall k\ge K\;\forall z\in\{0,1\}^*,\qquad |p_{\pi,E,A}(k,z)-p_{\phi,E,S}(k,z)|\le k^{-c}.
$$

The simulator can depend on $A$ but not on $E$, $k$ or $z$. The threshold can depend on the programs and $c$, not on $z$. Equivalently, for each such $E$, the supremum of the bit advantage over $z$ is a single negligible function of $k$.

**Quantitative emulation.** Fix a time-overhead function $\delta:\mathbb N\to\mathbb N$ and slack $\varepsilon:\mathbb N\to\mathbb R$. For every $A$ with clock bound $t_A(k)$ there is an $S$ whose time at each $k$ is at most $\delta(t_A(k))$. For every $E$, parameter $k$, time bound $t_E$ for $E$ at that parameter, and input $z$,

$$
d_{\rm TV}\bigl(X_{\pi,E,A}(k,z),X_{\phi,E,S}(k,z)\bigr)<\varepsilon(t_E).
$$

For a multiplicative slowdown $d$ take $\delta(t)=dt$. The comparison is strict, including at zero slack. On two bit laws $P,Q$, total variation is $|P(1)-Q(1)|$; there is no assertion that the laws of the entire views have that distance.

**Ideal protocols and the dummy.** A protocol realizes a functionality $\mathcal F$ if it emulates $I_{\mathcal F}$: its visible party identities forward API inputs and outputs to and from the trusted central machine, whose backdoor connects to the simulator. These party relays are not the dummy *adversary* $D$. The latter forwards an addressed command $(i,m)$ from $E$ to party $i$ and returns the source-tagged reply $(i,m')$.

In UC4SS the qualitative dummy criterion asks for one simulator $S_D$ for the forwarding adversary $D$ that works for every environment. The reduction runs $A$ inside a new environment $E_A$ and composes $A$ with $S_D$ to obtain $S_A$. It needs closed, efficiently interpretable machines for both constructions: relaying must preserve identifiers, ports, private coins, activation order and the final bit, with polynomial running time. Then the real experiments with $(E,A)$ and $(E_A,D)$ have equal laws, as do the ideal experiments with $(E_A,S_D)$ and $(E,S_A)$. The dummy comparison for $E_A$ therefore gives the desired comparison for $E$. This does not give unchanged quantitative bounds for the wrappers. The fixed machine set of UC4SS does not cover dynamically created machines in general UC.

## One-exchange bit protocols

The [one-exchange execution law](one-exchange-bit-protocols/exec.md), [qualitative comparison](one-exchange-bit-protocols/emulates.md), [strict quantitative comparison](one-exchange-bit-protocols/emulates-within.md) and [dummy reduction](one-exchange-bit-protocols/emulates-iff-dummy.md) specialize these ideas to one main party, a prescribed order of one-bit messages and uniform finite-register programs. The environment, intermediary and party are three wired roles, not three external caller identities of the protocol. Qualitative emulation here uses negligible final-bit advantage uniformly over all finite strings for each fixed environment. Its quantitative variant chooses a simulator for the intermediary and its given upper gate clock, before the environment, parameter and string; the return lookup counts towards the clock. Chaining two such comparisons composes their overhead functions and adds their slacks. Neither that transitivity result nor the one-exchange dummy criterion is the general joint-state composition theorem.

## Depends on

- [Computational indistinguishability of distribution ensembles](../../security-games/computational-indistinguishability-of-ensembles/computational-indistinguishability-of-ensembles.md)
- [Statistical indistinguishability of distribution ensembles](../../security-games/computational-indistinguishability-of-ensembles/statistical-indistinguishability-of-ensembles.md)
- [Efficient adversaries: one uniform probabilistic program on a unary security parameter](../../security-games/asymptotic-security/efficient-adversaries.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)
- [Bit advantage equals statistical distance](../../security-games/games-and-advantages/advantage-eq-dist.md)

## Sources

- R. Canetti, [*Universally Composable Security: A New Paradigm for Cryptographic Protocols*](https://eccc.weizmann.ac.il/report/2001/016/revision/6/download/), ECCC TR01-016, revision 6 (30 December 2018), §§4.1–4.3, Definitions 7–9 (execution, emulation and realization); §4.4 (nonbinary outputs; statistical and perfect emulation).
- R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slides 14–22 (static systems, execution and resource bounds), 23–24 (qualitative and quantitative emulation), 25–27 (ideal protocol and realization), 50–53 (dummy and simulator construction); Part 2, slides 62–76 (limits of static systems, creation, import and the general protocol experiment).
