# Equivalence of EUC and GUC emulation

Let $\bar{\mathcal{G}}$ be a shared functionality and let $\pi$ and $\phi$ be PPT (probabilistic polynomial-time) multi-party protocols such that $\pi$ and $\phi$ are $\bar{\mathcal{G}}$-subroutine respecting: each invokes no shared functionality other than possibly $\bar{\mathcal{G}}$ and is otherwise subroutine respecting ([Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)). Then $\pi$ GUC-emulates $\phi$ ([Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)) if and only if $\pi$ $\bar{\mathcal{G}}$-EUC-emulates $\phi$ ([Externalized UC (EUC) emulation](euc-emulation.md)).

## Proof sketch

GUC emulation implies $\bar{\mathcal{G}}$-EUC emulation, since a simulation that no environment of the GUC experiment can tell apart is in particular one that no $\bar{\mathcal{G}}$-externally constrained environment can tell apart. Conversely, by [Dummy-adversary forms of EUC and GUC emulation](guc-dummy-adversary.md) it suffices to simulate the dummy adversary $\mathcal{D}$. Let $\mathcal{S}$ be the EUC simulator for $\mathcal{D}$, and let $\tilde{\mathcal{S}}$ run a separate copy of $\mathcal{S}$ for each instance of $\pi$. Suppose an environment $\tilde{\mathcal{Z}}$ of the GUC experiment that invokes at most $m \ge 1$ instances of $\pi$, for a polynomial bound $m$ in the security parameter, tells $(\pi, \mathcal{D})$ apart from $(\phi, \tilde{\mathcal{S}})$ with nonnegligible advantage $\varepsilon$. In the hybrid execution with index $l$, for $0 \le l \le m$, the first $l$ instances are simulated by copies of $\mathcal{S}$ running with $\phi$ and the others are genuine instances of $\pi$; so for some $l$ with $1 \le l \le m$ the hybrids $l - 1$ and $l$ differ by at least $\varepsilon / m$. A $\bar{\mathcal{G}}$-externally constrained environment $\mathcal{Z}^*$ then runs $\tilde{\mathcal{Z}}$ internally, together with every ITI it invokes except $\bar{\mathcal{G}}$ and the $l$-th instance of $\pi$, relays the $l$-th instance to its own challenge session, and relays each call of an internally run ITI to $\bar{\mathcal{G}}$ through a dummy party with the same identifiers. Since $\pi$ and $\phi$ are $\bar{\mathcal{G}}$-subroutine respecting, $\bar{\mathcal{G}}$ is the only state that the internally run ITIs share with the challenge instance, whichever of $\pi$ and $\phi$ it runs, so $\mathcal{Z}^*$ distinguishes with advantage at least $\varepsilon / m$, which is nonnegligible, contradicting $\bar{\mathcal{G}}$-EUC emulation.

## Remarks

The source's claims beyond the statement above. The security loss is linear in the number of instances: an environment of the GUC experiment that invokes at most $m \ge 1$ instances of $\pi$ and distinguishes with advantage $\varepsilon$ yields a $\bar{\mathcal{G}}$-externally constrained environment that distinguishes with advantage at least $\varepsilon / m$ (Section 2.2.4, p. 18 and proof of Theorem 2.1, pp. 19–20). Taking for $\bar{\mathcal{G}}$ the null functionality, under which the dummy parties of a $\bar{\mathcal{G}}$-externally constrained environment receive nothing, so that such environments are in effect the environments of the basic UC experiment, the source concludes that $\pi$ GUC-emulates $\phi$ if and only if $\pi$ UC-emulates $\phi$ in the basic sense of [UC emulation](../uc-emulation.md) (Section 2.1, Corollary 2.2, p. 11; Section 2.2.4, p. 20). Within the scope of the statement above, this consequence holds when $\pi$ and $\phi$ are both subroutine respecting. Theorem 2.1 and Corollary 2.2 as printed assume only that $\pi$ is subroutine respecting (Section 2.1, p. 11); the proof of Theorem 2.1 runs instances of $\phi$ inside a $\bar{\mathcal{G}}$-externally constrained environment but argues only that instances of $\pi$ share state with the challenge instance through $\bar{\mathcal{G}}$ alone (Section 2.2.4, p. 19), so the statement above also assumes $\phi$ $\bar{\mathcal{G}}$-subroutine respecting.

## Depends on

- [Generalized universal composability (GUC) with global setup](generalized-uc-global-setup.md)
- [Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)
- [Externalized UC (EUC) emulation](euc-emulation.md)

## Proof depends on

- [Dummy-adversary forms of EUC and GUC emulation](guc-dummy-adversary.md)
- [Shared functionalities and subroutine respecting protocols](guc-shared-functionalities.md)
- [Externalized UC (EUC) emulation](euc-emulation.md)

## Sources

- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", *Theory of Cryptography (TCC 2007)*, LNCS 4392, Springer, 2007, pp. 61–85, Section 2, Theorem 1, p. 71, and Corollary 1, p. 72 (the proof is left to the full version) ([DOI 10.1007/978-3-540-70936-7_4](https://doi.org/10.1007/978-3-540-70936-7_4)).
- R. Canetti, Y. Dodis, R. Pass and S. Walfish, "Universally Composable Security with Global Setup", full version dated 3 October 2007, Section 2.1, Theorem 2.1, p. 11 (statement), and Section 2.2.4, proof of Theorem 2.1, pp. 18–20; authors' copy: <https://cs.nyu.edu/~dodis/ps/uc-global.pdf>.
