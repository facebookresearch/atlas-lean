# Dummy-adversary forms of EUC and GUC emulation

Let $\mathcal{D}$ be the *dummy adversary*, which forwards every message of the environment to the network communication of the challenge protocol and every message it receives back to the environment, unchanged. Let $\bar{\mathcal{G}}$ be a shared functionality and let $\pi$ and $\phi$ be PPT (probabilistic polynomial-time) multi-party protocols. For an environment $\mathcal{Z}$ of the GUC execution experiment, which may invoke ITIs with arbitrary code and session identifiers ([Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)), write $\mathrm{GEXEC}_{\pi, \mathcal{A}, \mathcal{Z}}$ for its output with challenge protocol $\pi$ and adversary $\mathcal{A}$.

1. $\pi$ GUC-emulates $\phi$ if and only if there is a PPT adversary $\mathcal{S}$ such that $\mathrm{GEXEC}_{\phi, \mathcal{S}, \mathcal{Z}}$ and $\mathrm{GEXEC}_{\pi, \mathcal{D}, \mathcal{Z}}$ are indistinguishable for every PPT environment $\mathcal{Z}$ of the GUC experiment.
2. If $\pi$ is $\bar{\mathcal{G}}$-subroutine respecting ([Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)), then $\pi$ $\bar{\mathcal{G}}$-EUC-emulates $\phi$ ([Externalized UC (EUC) emulation](euc-emulation.md)) if and only if there is a PPT adversary $\mathcal{S}$ such that $\mathrm{EXEC}^{\bar{\mathcal{G}}}_{\phi, \mathcal{S}, \mathcal{Z}}$ and $\mathrm{EXEC}^{\bar{\mathcal{G}}}_{\pi, \mathcal{D}, \mathcal{Z}}$ are indistinguishable for every $\bar{\mathcal{G}}$-externally constrained environment $\mathcal{Z}$.

## Proof sketch

The source states that the proofs are the same as for basic UC emulation ([Completeness of the dummy adversary](uc-dummy-adversary.md)). One direction takes $\mathcal{A} = \mathcal{D}$. For the other, given the simulator $\mathcal{S}$ for $\mathcal{D}$, the simulator for an arbitrary adversary $\mathcal{A}$ runs $\mathcal{A}$ internally against $\mathcal{S}$, and an environment that tells this simulator apart from $\mathcal{A}$ becomes, by running $\mathcal{A}$ internally, an environment that tells $\mathcal{S}$ apart from $\mathcal{D}$.

## Depends on

- [Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)
- [Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)
- [Externalized UC (EUC) emulation](euc-emulation.md)

## Proof depends on

- [Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)
- [Externalized UC (EUC) emulation](euc-emulation.md)

## Informally uses

- [Completeness of the dummy adversary](uc-dummy-adversary.md)

## Sources

- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", *Theory of Cryptography (TCC 2007)*, LNCS 4392, Springer, 2007, pp. 61–85, Section 2, Theorems 1 and 2, pp. 71–72, whose proofs, where these formulations are used, are left to the full version ([DOI 10.1007/978-3-540-70936-7_4](https://doi.org/10.1007/978-3-540-70936-7_4)).
- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", full version dated 3 October 2007, Section 2.2.2, Definition 1, p. 15 (GUC emulation and $\mathrm{GEXEC}$), and Section 2.2.4, proof of Theorem 2.1, p. 19 (clause 2) and proof of Theorem 2.3, p. 20 (clause 1), where both formulations are stated with the remark that their proofs are the same as for basic UC emulation; authors' copy: <https://cs.nyu.edu/~dodis/ps/uc-global.pdf>.
