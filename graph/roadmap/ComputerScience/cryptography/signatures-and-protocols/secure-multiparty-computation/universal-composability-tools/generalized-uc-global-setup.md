# Generalized universal composability (GUC) with global setup

Generalized universal composability extends Canetti's UC model by allowing a shared global setup functionality $\mathcal{G}$ to be accessed directly by both the challenge protocol and the environment.

In standard UC execution, an ideal setup functionality such as $\mathcal{F}_{\mathrm{CRS}}$ is local to a single protocol session and inaccessible directly to the environment $\mathcal{Z}$. In *Generalized Universal Composability (GUC)* (Canetti–Dodis–Pass–Walfish, 2007), fix a *shared (global) functionality* $\mathcal{G}$ (for example, a global common reference string $\mathcal{G}_{\mathrm{CRS}}$ or public-key infrastructure $\mathcal{G}_{\mathrm{PKI}}$).

- A *$\mathcal{G}$-shared-state environment* $\mathcal{Z}$ is a PPT interactive Turing machine that may invoke arbitrary external protocol sessions accessing the same single instance of $\mathcal{G}$, in addition to interacting with the challenge session of protocol $\pi$ and adversary $\mathcal{A}$.
- A protocol $\pi$ *GUC-emulates* $\phi$ with respect to shared functionality $\mathcal{G}$ if for every PPT adversary $\mathcal{A}$ there exists a PPT simulator $\mathcal{S}$ such that for every $\mathcal{G}$-shared-state PPT environment $\mathcal{Z}$, the output distributions $\mathrm{EXEC}_{\pi, \mathcal{A}, \mathcal{Z}}^{\mathcal{G}}$ and $\mathrm{EXEC}_{\phi, \mathcal{S}, \mathcal{Z}}^{\mathcal{G}}$ are computationally indistinguishable.
- *Externally constrained UC (EUC)* is the special case in which $\mathcal{Z}$ interacts directly with $\mathcal{G}$ and a single challenge session (no extra arbitrary external protocols), while $\mathcal{S}$ still cannot program $\mathcal{G}$'s global state.

## Depends on

- [UC emulation](../uc-emulation.md)
- [Interactive machines, linking and the single-token execution model](uc-interactive-machines.md)

## Proof depends on

- [UC emulation](../uc-emulation.md)
- [Interactive machines, linking and the single-token execution model](uc-interactive-machines.md)

## Sources

- R. Canetti, Y. Dodis, R. Pass, and S. Walfish, "Universally Composable Security with Global Setup", *TCC 2007*, LNCS 4392, Sections 2–3 ([DOI 10.1007/978-3-540-70936-7_4](https://doi.org/10.1007/978-3-540-70936-7_4)).
