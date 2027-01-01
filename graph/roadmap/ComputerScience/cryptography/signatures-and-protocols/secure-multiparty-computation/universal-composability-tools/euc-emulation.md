# Externalized UC (EUC) emulation

Let $\bar{\mathcal{G}}$ be a shared functionality ([Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)). A *$\bar{\mathcal{G}}$-externally constrained environment* $\mathcal{Z}$ is an environment of the basic UC execution experiment ([UC emulation](../uc-emulation.md)) that is in addition allowed to give inputs to and receive outputs from a single instance of $\bar{\mathcal{G}}$: it invokes one adversary, the parties of one session of the challenge protocol, one ITI running $\bar{\mathcal{G}}$, and dummy parties with identities outside the challenge session, each of which only forwards the inputs it receives from $\mathcal{Z}$ to $\bar{\mathcal{G}}$ and the outputs of $\bar{\mathcal{G}}$ back to $\mathcal{Z}$; it invokes no other ITI. For a protocol $\pi$, an adversary $\mathcal{A}$ and such an environment $\mathcal{Z}$, write $\mathrm{EXEC}^{\bar{\mathcal{G}}}_{\pi, \mathcal{A}, \mathcal{Z}}$ for the output of $\mathcal{Z}$ in this experiment with challenge protocol $\pi$.

Let $\pi$ and $\phi$ be PPT (probabilistic polynomial-time) multi-party protocols, with $\pi$ $\bar{\mathcal{G}}$-subroutine respecting. Then $\pi$ *EUC-emulates $\phi$ with respect to $\bar{\mathcal{G}}$*, or *$\bar{\mathcal{G}}$-EUC-emulates* $\phi$, if for every PPT adversary $\mathcal{A}$ there is a PPT adversary $\mathcal{S}$ such that for every $\bar{\mathcal{G}}$-externally constrained environment $\mathcal{Z}$ the outputs $\mathrm{EXEC}^{\bar{\mathcal{G}}}_{\phi, \mathcal{S}, \mathcal{Z}}$ and $\mathrm{EXEC}^{\bar{\mathcal{G}}}_{\pi, \mathcal{A}, \mathcal{Z}}$ are indistinguishable, as in [UC emulation](../uc-emulation.md). As everywhere in this framework, every machine, environments included, is polynomial-time bounded. A protocol $\pi$ *$\bar{\mathcal{G}}$-EUC-realizes* an ideal functionality $\mathcal{F}$ if it $\bar{\mathcal{G}}$-EUC-emulates the ideal protocol $\mathrm{IDEAL}_{\mathcal{F}}$; the shared functionality $\bar{\mathcal{G}}$ is then present both in the execution of $\pi$ and in that of $\mathrm{IDEAL}_{\mathcal{F}}$.

## Remarks

Other pages state related definitions: [Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md) defines GUC emulation, against environments that may invoke arbitrary protocols sharing $\bar{\mathcal{G}}$. EUC emulation is not only GUC emulation with a single challenge session: a $\bar{\mathcal{G}}$-externally constrained environment runs no protocol other than the one challenge session, and reaches nothing external except the one instance of $\bar{\mathcal{G}}$, directly or through dummy parties that only relay to it.

The dummy parties follow the proof of Theorem 2.1 in the full version (Section 2.2.4, pp. 18–20), where the environment built there relays calls to $\bar{\mathcal{G}}$ through dummy parties with the identities of the callers; the description of the experiment in Section 2.2.3 (pp. 17–18) lists only the challenge session and $\bar{\mathcal{G}}$.

## Depends on

- [UC emulation](../uc-emulation.md)
- [Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)

## Proof depends on

None.

## Sources

- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", *Theory of Cryptography (TCC 2007)*, LNCS 4392, Springer, 2007, pp. 61–85, Section 2, p. 68 (all machines polynomial-time bounded) and p. 71 (externally constrained environments and EUC emulation, described informally; the formal definition is left to the full version) ([DOI 10.1007/978-3-540-70936-7_4](https://doi.org/10.1007/978-3-540-70936-7_4)).
- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", full version dated 3 October 2007, Section 2.1, p. 7 (all machines polynomial-time bounded) and Section 2.2.3, Definition 2 and the definition of $\bar{\mathcal{G}}$-EUC secure realization, pp. 17–18, and Section 2.2.4, proof of Theorem 2.1, pp. 18–20 (dummy parties relaying to $\bar{\mathcal{G}}$); authors' copy: <https://cs.nyu.edu/~dodis/ps/uc-global.pdf>.
