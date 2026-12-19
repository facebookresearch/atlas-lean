# Translation numbers of circle lifts

For a nondecreasing lift $f:ℝ→ℝ$ satisfying $f(x+1)=f(x)+1$, Mathlib defines its translation number as the real limit, along natural $n$ tending to infinity, of $f^{2^n}(0)/2^n$, where the superscript denotes iteration.

## Idea

For a translation $f(x)=x+c$, the displacement after $m$ steps is $mc$. Every quotient used by the definition is then exactly $c$, independently of the sample length.

## Statements

- [Asymptotic displacement on the real line](asymptotic-displacement-on-the-real-line.md) — `CircleDeg1Lift.translationNumber`.
