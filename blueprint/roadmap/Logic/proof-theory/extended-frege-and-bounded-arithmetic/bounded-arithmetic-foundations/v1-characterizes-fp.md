# Witnessing theorem for V^1 and characterization of FP

The $\Sigma^B_1$-definable two-sorted functions of Cook and Nguyen's theory $V^1$ are precisely the polynomial-time computable functions $\mathrm{FP}$, providing the two-sorted analogue of Buss's witnessing theorem for $S^1_2$.

Let $V^1 = V^0 + \Sigma^B_1\text{-}\mathrm{COMP}$ be the two-sorted theory for polynomial time, and let $VPV$ denote Cook and Nguyen's universal two-sorted theory for $\mathrm{FP}$ (whose language extends $\mathcal{L}^2_A$ with function symbols for all polynomial-time two-sorted functions).

**Theorem (Cook–Nguyen).**

1. *Witnessing theorem for $V^1$:* Let $\varphi(\bar{x}, \bar{X}, Y)$ be a $\Sigma^B_0$-formula such that $V^1 \vdash \forall \bar{x}\, \forall \bar{X}\, \exists Y\, \varphi(\bar{x}, \bar{X}, Y)$. Then there exists a polynomial-time computable string function $F(\bar{x}, \bar{X}) \in \mathrm{FP}$ such that $\mathbb{N}_2 \models \forall \bar{x}\, \forall \bar{X}\, \varphi(\bar{x}, \bar{X}, F(\bar{x}, \bar{X}))$ (and in $VPV$, $F$ is represented by a term provably witnessing $\varphi$).
2. *Exact characterization of $\mathrm{FP}$:* A two-sorted function (taking unary number inputs and binary string inputs) is $\Sigma^B_1$-definable in $V^1$ if and only if it is computable in deterministic polynomial time.
3. Furthermore, $V^1$ proves the $\Sigma^B_1$-replacement axiom scheme $\mathrm{BB}\Sigma^B_1$ (collection for $\Sigma^B_1$-formulas), and the conservative extension $V^1(VPV)$ in the language of $VPV$ is $\forall \Sigma^B_1$-conservative over $VPV$.

**Proof sketch.** Every polynomial-time function is computed by a Turing machine whose polynomial-length computation table exists by $\Sigma^B_1\text{-}\mathrm{IND}$ (encoding each configuration as a string and iterating polynomially many steps via $\Sigma^B_0$-comprehension), so every $\mathrm{FP}$ function is $\Sigma^B_1$-definable in $V^1$. Conversely, free-cut elimination in the two-sorted sequent calculus $\mathrm{LK}^2\text{-}V^1$ witnesses every sequent in a proof of $\exists Y\, \varphi$ by polynomial-time functions, where each $\Sigma^B_1$-induction inference iterates a polynomial-time step function $n$ times (the unary number parameter $n$ plays the role of $|x|$ in one-sorted $S^1_2$).

## Depends on

- [Cook–Nguyen two-sorted theory V^1](two-sorted-theory-v1.md)
- [Cobham's function-algebra characterization of polynomial time](cobham-characterization-of-fp.md)

## Proof depends on

- [Cook–Nguyen two-sorted theory V^1](two-sorted-theory-v1.md)
- [Cobham's function-algebra characterization of polynomial time](cobham-characterization-of-fp.md)
- [Parikh's theorem for bounded arithmetic](parikh-theorem-for-bounded-arithmetic.md)

## Sources

- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter VI, Sections VI.2–VI.4, Theorem VI.2.2 and Theorem VI.4.1: characterizing $\mathrm{P}$ and $\mathrm{FP}$ by $V^1$ and Witnessing Theorem for $V^1$; Chapter VIII, Section VIII.2: $VPV$ and $\forall \Sigma^B_1$-conservativity of $V^1(VPV)$ over $VPV$).
