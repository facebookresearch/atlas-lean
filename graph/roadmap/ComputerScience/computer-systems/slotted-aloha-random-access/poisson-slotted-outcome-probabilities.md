# Slot outcome probabilities under Poisson attempts

In the idealized slotted multiaccess model, let $Y$ be the number of attempts in a slot, with Poisson law of mean $G\ge 0$. The slot is idle if $Y=0$, successful if $Y=1$, and a collision if $Y\ge 2$. The probability distribution on these three outcomes, in that order, is $(e^{-G},Ge^{-G},1-(1+G)e^{-G})$.

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Poisson law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

## Proof depends on

None.

## Sources

- D. Bertsekas and R. Gallager, *Data Networks*, 2nd ed., Prentice Hall, 1992, Section 4.2.2, p. 278; Section 4.2.3, pp. 282–283. <https://web.mit.edu/dimitrib/www/Multiaccess_Data_Nets.pdf>
