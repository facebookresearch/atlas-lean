# VTC^0 corresponds to TC^0-Frege

The two-sorted theory $VTC^0$ proves the reflection principle for constant-depth threshold logic ($\mathrm{TC}^0$-Frege / bounded-depth $\mathrm{PTK}$), and every $\Sigma^B_0$-theorem of $VTC^0$ translates into polynomial-size constant-depth $\mathrm{TC}^0$-Frege proofs.

Let $\mathrm{PTK}$ denote Cook and Nguyen's propositional threshold sequent calculus (equivalent to $\mathrm{TC}^0$-Frege, with negation and unbounded-fan-in threshold connectives $\mathsf{Th}_i$), and let $d\text{-}\mathrm{PTK}$ denote proofs in $\mathrm{PTK}$ of threshold depth at most $d$.

**Theorem (Cook–Nguyen).**

1. *Propositional translation:* For every $\Sigma^B_0$-formula $\varphi(\bar{x}, \bar{X})$, if $VTC^0 \vdash \forall \bar{x}\, \forall \bar{X}\, \varphi(\bar{x}, \bar{X})$, then there exist constants $d \ge 1$ and $c \ge 1$ such that the propositional translations $\llbracket \varphi \rrbracket_{\bar{m}, \bar{n}}$ have $d\text{-}\mathrm{PTK}$ ($\mathrm{TC}^0$-Frege) proofs of size at most $(\max(\bar{m}, \bar{n}) + 2)^c$, constructible in polynomial time (indeed in $\mathrm{FTC}^0$).
2. *Reflection:* For every fixed threshold depth $d \ge 1$, $VTC^0$ proves the soundness (reflection principle) of $d\text{-}\mathrm{PTK}$.
3. *Optimality for $VTC^0$:* If $P$ is any propositional proof system whose reflection principle is provable in $VTC^0$, then bounded-depth $\mathrm{PTK}$ ($\mathrm{TC}^0$-Frege) p-simulates $P$.

**Proof sketch.** For (1), eliminate free cuts in $\mathrm{LK}^2\text{-}VTC^0$ and translate $\mathrm{NUMONES}$ instances directly using threshold connectives $\mathsf{Th}_k$ to represent unary prefix counts, translating each inference of $V^0$ and $\mathrm{NUMONES}$ into constant threshold depth and polynomial size. For (2), $VTC^0$ evaluates depth-$d$ threshold formulas in $\mathrm{FTC}^0$ using $\mathrm{NUMONES}$ and proves soundness by induction on proof length. Part (3) follows by applying the translation (1) to the $VTC^0$-proof of $\mathrm{RFN}(P)$.

## Depends on

- [Cook–Nguyen two-sorted theory VTC^0](two-sorted-theory-vtc0.md)
- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Reflection principle of a propositional proof system](../optimal-proof-systems-and-incompleteness/reflection-principle-of-a-proof-system.md)

## Proof depends on

- [Definable functions of V^0 and VTC^0 characterize FAC^0 and FTC^0](vtc0-characterizes-ftc0.md)
- [V^0 and VNC^1 correspond to bounded-depth Frege and Frege](../bounded-arithmetic-correspondences/v0-and-vnc1-correspond-to-bounded-depth-frege-and-frege.md)
- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)

## Sources

- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter X, Section X.4, pp. 428–442: $\mathrm{PTK}$, reflection principles for bounded-depth $\mathrm{PTK}$ in $VTC^0$, and propositional translation for $VTC^0$).
- P. Nguyen and S. Cook, "Theories for $TC^0$ and other small complexity classes", *Logical Methods in Computer Science* 2(1:3):1–39, 2006, [doi:10.2168/LMCS-2(1:3)2006](https://doi.org/10.2168/LMCS-2(1:3)2006) (Section 3.3).
