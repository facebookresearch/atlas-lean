# Definable functions of V^0 and VTC^0 characterize FAC^0 and FTC^0

The $\Sigma^B_1$-definable functions of $V^0$ are precisely the uniform $\mathrm{FAC}^0$ functions, and the $\Sigma^B_1$-definable functions of $VTC^0$ are precisely the uniform $\mathrm{FTC}^0$ functions, separating $V^0$ strictly from $VTC^0$.

In Cook and Nguyen's two-sorted setting, a function $F(\bar{x}, \bar{X})$ (returning a number or a finite string) is *$\Sigma^B_1$-definable in a theory $T$* if there exists a $\Sigma^B_1$-formula $\varphi(\bar{x}, \bar{X}, Y)$ (with a polynomially bounded length condition) defining the graph of $F$ in the standard model such that $T \vdash \forall \bar{x}\, \forall \bar{X}\, \exists! Y\, \varphi(\bar{x}, \bar{X}, Y)$.

**Theorem (Cook–Nguyen).**

1. *Characterization of $\mathrm{FAC}^0$:* A two-sorted function is $\Sigma^B_1$-definable in $V^0$ if and only if it belongs to uniform $\mathrm{FAC}^0$ (functions computable by uniform constant-depth polynomial-size Boolean circuits with unbounded-fan-in AND/OR gates, equivalently definable by $\Sigma^B_0$-bit-graphs).
2. *Characterization of $\mathrm{FTC}^0$:* A two-sorted function is $\Sigma^B_1$-definable in $VTC^0$ if and only if it belongs to uniform $\mathrm{FTC}^0$ (functions computable by uniform constant-depth polynomial-size threshold circuits).
3. *Separation and pigeonhole principle:* Because $\mathrm{MAJ} \notin \mathrm{AC}^0$, $V^0$ cannot prove $\mathrm{NUMONES}$, so $V^0 \subsetneq VTC^0$. Independently, $VTC^0$ proves the $\Sigma^B_0$-pigeonhole principle $\mathrm{PHP}$ by counting via $\mathrm{NUMONES}$ (Cook–Nguyen, Section IX.3.5), whereas $V^0$ does not prove $\mathrm{PHP}$ (by the propositional translation of $V^0$ into bounded-depth Frege and the Ajtai / Pitassi–Beame–Impagliazzo / Krajíček–Pudlák–Woods lower bounds).

**Proof sketch.** For $V^0$, free-cut elimination in the two-sorted sequent calculus $\mathrm{LK}^2\text{-}V^0$ witnesses every $\Sigma^B_1$-theorem directly by $\mathrm{FAC}^0$ functions via $\Sigma^B_0$-comprehension; conversely, every $\mathrm{FAC}^0$ bit-graph is $\Sigma^B_0$-definable and provably total by $\Sigma^B_0\text{-}\mathrm{COMP}$. For $VTC^0$, adding $\mathrm{NUMONES}$ is equivalent to closing $\mathrm{FAC}^0$ under $\mathrm{AC}^0$-reductions to majority/counting, and witnessing in the universal conservative extension $\overline{VTC^0}$ extracts $\mathrm{FTC}^0$ functions.

## Depends on

- [The two-sorted theories V^0 and VNC^1](../bounded-arithmetic-correspondences/two-sorted-theories-v0-and-vnc1.md)
- [Cook–Nguyen two-sorted theory VTC^0](two-sorted-theory-vtc0.md)

## Proof depends on

- [The two-sorted theories V^0 and VNC^1](../bounded-arithmetic-correspondences/two-sorted-theories-v0-and-vnc1.md)
- [Cook–Nguyen two-sorted theory VTC^0](two-sorted-theory-vtc0.md)
- [Parikh's theorem for bounded arithmetic](parikh-theorem-for-bounded-arithmetic.md)
- [V^0 and VNC^1 correspond to bounded-depth Frege and Frege](../bounded-arithmetic-correspondences/v0-and-vnc1-correspond-to-bounded-depth-frege-and-frege.md)

## Sources

- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter V, Section V.5: Witnessing Theorem for $V^0$ and $\mathrm{FAC}^0$; Chapter IX, Sections IX.3.2–IX.3.5: $VTC^0$ characterizes $\mathrm{FTC}^0$ and proves $\mathrm{PHP}$).
- P. Nguyen and S. Cook, "Theories for $TC^0$ and other small complexity classes", *Logical Methods in Computer Science* 2(1:3):1–39, 2006, [doi:10.2168/LMCS-2(1:3)2006](https://doi.org/10.2168/LMCS-2(1:3)2006) (Theorem 3.4: $\Sigma^B_1$-definable functions of $VTC^0$ are $\mathrm{FTC}^0$).
