# Precise p-value merging function

**Precise p-value merging function** (Vovk and Wang 2020, Eq. (6)). A merging function
$F : [0, 1]^K \to \mathbb{R}$ (`IsMergingFunction`) is precise if, for every
$\varepsilon \in (0, 1)$, the supremum of $\mathbb{P}(F(U_1, \dots, U_K) \le \varepsilon)$
equals $\varepsilon$, the supremum taken over all probability spaces $(\Omega, \mathbb{P})$ with
$\Omega$ in `Type` and all random variables $U_1, \dots, U_K : \Omega \to [0, 1]$, each
uniformly distributed on $[0, 1]$, with arbitrary dependence (`mergingSup F ε = ε`).
