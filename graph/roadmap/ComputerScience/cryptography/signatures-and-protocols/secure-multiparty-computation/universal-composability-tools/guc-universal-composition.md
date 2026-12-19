# Generalized universal composition theorem

If protocols $\pi$ and $\phi$ are both $\bar{\mathcal{G}}$-subroutine respecting and $\pi$ EUC-emulates $\phi$ with respect to the shared functionality $\bar{\mathcal{G}}$, then replacing $\phi$ by $\pi$ inside a larger protocol $\rho$ yields a protocol that GUC-emulates $\rho$, provided that the sub-parties of each instance of $\rho$ exchange inputs and outputs only with parties and sub-parties of that same instance and with instances of shared functionalities.

Let $\bar{\mathcal{G}}$ be a shared functionality and let $\rho$, $\pi$ and $\phi$ be PPT (probabilistic polynomial-time) multi-party protocols such that $\rho$ invokes $\phi$ as a sub-protocol. Write $\rho^{\pi/\phi}$ for the protocol that invokes $\pi$ wherever $\rho$ invokes $\phi$. Suppose that $\phi$ and $\pi$ are both $\bar{\mathcal{G}}$-subroutine respecting ([Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)), and that $\pi$ $\bar{\mathcal{G}}$-EUC-emulates $\phi$ ([Externalized UC (EUC) emulation](euc-emulation.md)). Suppose also that $\rho$ is subroutine respecting apart from shared functionalities: no sub-party of an instance of $\rho$ gives output to, or receives input from, an ITI that is neither a party nor a sub-party of that instance, except instances of shared functionalities. Then $\rho^{\pi/\phi}$ GUC-emulates $\rho$ ([Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)).

## Proof sketch

By [Equivalence of EUC and GUC emulation](euc-guc-equivalence.md), $\pi$ GUC-emulates $\phi$, and by [Dummy-adversary forms of EUC and GUC emulation](guc-dummy-adversary.md) there is an adversary $\mathcal{S}$ with $\mathrm{GEXEC}_{\pi, \mathcal{D}, \mathcal{Z}_\pi}$ indistinguishable from $\mathrm{GEXEC}_{\phi, \mathcal{S}, \mathcal{Z}_\pi}$ for every environment $\mathcal{Z}_\pi$ of the GUC experiment; it suffices to build $\mathcal{A}_\rho$ with $\mathrm{GEXEC}_{\rho^{\pi/\phi}, \mathcal{D}, \mathcal{Z}}$ indistinguishable from $\mathrm{GEXEC}_{\rho, \mathcal{A}_\rho, \mathcal{Z}}$ for every such $\mathcal{Z}$. Since $\mathcal{S}$ already handles many instances, $\mathcal{A}_\rho$ runs a single copy of $\mathcal{S}$, relays to it the messages that $\mathcal{Z}$ addresses to instances of $\pi$ that are sub-parties of instances of $\rho$, and relays the messages of $\mathcal{S}$ to and from the corresponding instances of $\phi$. From an environment $\mathcal{Z}$ that tells the two executions apart, build $\mathcal{Z}_\pi$: it runs $\mathcal{Z}$, a copy of $\mathcal{A}_\rho$ that talks to the external adversary in place of $\mathcal{S}$, and every instance of $\rho$ internally, invokes every other ITI externally, and relays the calls of the internal instances of $\rho$ to shared functionalities through dummy parties with the same identifiers. Since instances of $\rho$ share state with other ITIs only through shared functionalities, this internal simulation is faithful. Then $\mathrm{GEXEC}_{\pi, \mathcal{D}, \mathcal{Z}_\pi} = \mathrm{GEXEC}_{\rho^{\pi/\phi}, \mathcal{D}, \mathcal{Z}}$ and $\mathrm{GEXEC}_{\phi, \mathcal{S}, \mathcal{Z}_\pi} = \mathrm{GEXEC}_{\rho, \mathcal{A}_\rho, \mathcal{Z}}$, so $\mathcal{Z}_\pi$ contradicts the GUC emulation of $\phi$ by $\pi$. No hybrid argument is needed beyond the one inside the equivalence.

## Remarks

The source's claims beyond the statement above. Passing from EUC to GUC emulation through [Equivalence of EUC and GUC emulation](euc-guc-equivalence.md) costs the loss in exact security stated there (Section 2.2.4, proof of Theorem 2.3, p. 20). Theorem 2.3 as printed places no condition on $\rho$, and the text after it says that $\rho$ need not be subroutine respecting (Section 2.1, p. 11; Theorem 2 and the text after it in the proceedings version, p. 72). The statement above is therefore weaker than the printed theorem: it adds the assumption on $\rho$ that the proof uses, where the instances of $\rho$ are simulated inside an environment on the grounds that $\rho$ is subroutine respecting, so that they share state with other ITIs only through shared functionalities (Section 2.2.4, proof of Theorem 2.3, p. 21). That the proof uses this assumption does not show that the printed form without it fails.

Other pages state related results: the [Universal composition theorem](../universal-composition-theorem.md) for basic UC emulation and [Universal composition with joint state and multi-session composition](uc-joint-state-composition.md).

## Depends on

- [Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)
- [Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)
- [Externalized UC (EUC) emulation](euc-emulation.md)

## Proof depends on

- [Equivalence of EUC and GUC emulation](euc-guc-equivalence.md)
- [Dummy-adversary forms of EUC and GUC emulation](guc-dummy-adversary.md)
- [Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)
- [Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)

## Sources

- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", *Theory of Cryptography (TCC 2007)*, LNCS 4392, Springer, 2007, pp. 61–85, Section 2, Theorem 2 (Generalized Universal Composition), p. 72 (statement, the definition of $\rho^{\pi/\phi}$ and the remark that $\rho$ need not be subroutine respecting; the proof is left to the full version) ([DOI 10.1007/978-3-540-70936-7_4](https://doi.org/10.1007/978-3-540-70936-7_4)).
- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", full version dated 3 October 2007, Section 2.1, Theorem 2.3 (Generalized Universal Composition), p. 11 (statement, and the definition of $\rho^{\pi/\phi}$), and Section 2.2.4, proof of Theorem 2.3, pp. 20–22; authors' copy: <https://cs.nyu.edu/~dodis/ps/uc-global.pdf>.
