# Boundary-controlled chemotherapy in reaction–diffusion models

Morgan, Tang and Yin study a quasilinear reaction–diffusion model for normal, tumour and immune cells and a chemotherapeutic drug injected through the boundary. The injection is switched off when the normal-cell density falls below a prescribed level. The results below separate the model's well-posedness, large-time dynamics and boundary-control problem.

## Well-posedness

- [Global existence of nonnegative bounded weak solutions](../../exists-global-weak-solution.md)
- [Uniqueness of weak solutions for Hölder continuous diffusivities](../../weak-solution-unique.md)
- [A weak solution bounded uniformly in time](../../exists-global-weak-solution-bounded-by.md)

## Large-time dynamics

- [Decay of the drug concentration](../../tendsto-e-lp-norm-drug.md)
- [Eventual positive lower bound of the immune cells](../../immune-eventually-ge.md)
- [Exponential elimination of the tumour](../../tumour-exponential-decay.md)

## Boundary-control optimization

- [Existence of an optimal injection rate](../../exists-is-optimal-rate.md)
- [Linearized system at an optimal injection rate](../../exists-is-linearized-solution.md)

In arXiv:2408.02227v2, Corollary 2.5 calls the solution operators a semigroup and states that it has a maximal attractor under (H1)–(H4) with the constant $A_1$ of (H2) independent of time, although those hypotheses still permit time-dependent coefficients and inputs. In (H5) and the proof of Theorem 2.7, $R_0$ is used both for the terminal-window bound and for the global growth-rate bound of (H1); if those bounds are distinct, the recurrence (13)–(14) retains an additive term. Section 3.2 calls Theorem 3.3 a first-order optimality condition, while the theorem itself asserts only that the linearized system (16)–(17) has a weak solution.

## Sources

- Jeff Morgan, Bao Quoc Tang, Hong-Ming Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Theorem 2.3, Proposition 2.4, Corollary 2.5, (H5), Lemma 2.6, Theorem 2.7 with (12)–(14), Section 3, Lemma 3.2 and Theorems 3.1 and 3.3, <https://doi.org/10.48550/arXiv.2408.02227>.
