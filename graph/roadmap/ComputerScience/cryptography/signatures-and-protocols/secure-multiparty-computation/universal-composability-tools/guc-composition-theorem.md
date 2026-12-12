# Universal composition with global setup (GUC composition theorem)

If a protocol $\pi$ EUC-emulates $\phi$ relative to a shared global functionality $\mathcal{G}$, then replacing any number of concurrent $\phi$ sessions by $\pi$ preserves security even when all sessions and the environment share $\mathcal{G}$.

Let $\mathcal{G}$ be a shared global setup functionality, and let $\rho$, $\phi$, and $\pi$ be PPT protocols in the $\mathcal{G}$-hybrid model such that $\phi$ is a subroutine of $\rho$, and $\phi$ and $\pi$ are $\mathcal{G}$-subroutine-respecting (subroutine-respecting apart from calls to $\mathcal{G}$); $\rho$ need not be subroutine-respecting.

**Theorem (Canetti–Dodis–Pass–Walfish).**

1. (*Equivalence of EUC and GUC*) For $\mathcal{G}$-subroutine-respecting $\pi$, $\pi$ GUC-emulates $\phi$ with respect to $\mathcal{G}$ if and only if $\pi$ EUC-emulates $\phi$ with respect to $\mathcal{G}$.
2. (*GUC universal composition*) If $\pi$ EUC-emulates $\phi$ with respect to $\mathcal{G}$, then the composed protocol $\rho^{\phi \to \pi}$ (replacing every session of $\phi$ in $\rho$ by a session of $\pi$, all sharing the same single instance of $\mathcal{G}$) GUC-emulates $\rho$ with respect to $\mathcal{G}$.

## Proof sketch

Fold all external sessions invoked by a $\mathcal{G}$-shared-state environment $\mathcal{Z}$ into an emulating EUC environment $\mathcal{Z}'$ that forwards their queries to $\mathcal{G}$ directly, proving EUC implies GUC via completeness of the dummy adversary. For composition, apply a polynomial hybrid argument over the sessions of $\phi$ inside $\rho$: in hybrid $i$, the environment runs $\rho$ together with $\pi$ in the first $i$ sessions and $\phi$ in the remaining sessions, all forwarding calls to the single shared global instance $\mathcal{G}$.

## Expansion

Break down into: (1) formal definition of $\mathcal{G}$-subroutine-respecting protocols and external session folding; (2) completeness of the dummy adversary in the $\mathcal{G}$-shared-state model; (3) equivalence of EUC and GUC emulation; and (4) the multi-session hybrid reduction for $\rho^{\phi \to \pi}$ with a single shared global $\mathcal{G}$.

## Depends on

- [Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)
- [Universal composition theorem](../universal-composition-theorem.md)
- [Universal composition with joint state and multi-session composition](uc-joint-state-composition.md)

## Proof depends on

- [Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)
- [Universal composition theorem](../universal-composition-theorem.md)
- [Completeness of the dummy adversary](uc-dummy-adversary.md)
- [Universal composition with joint state and multi-session composition](uc-joint-state-composition.md)

## Sources

- R. Canetti, Y. Dodis, R. Pass, and S. Walfish, "Universally Composable Security with Global Setup", *TCC 2007*, LNCS 4392 ([DOI 10.1007/978-3-540-70936-7_4](https://doi.org/10.1007/978-3-540-70936-7_4)); full version, IACR ePrint 2006/432, Theorems 2.1 and 2.3.
