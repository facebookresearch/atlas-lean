# Incompatible dilations for transport and Airy dispersion

On the real line consider the constant-coefficient evolution equation $u_t=u_x+u_{xxx}$ with classical derivatives. There are no real exponents $\alpha,\beta$ for which the dilations

$$u_\lambda(x,t)=\lambda^\beta u(\lambda x,\lambda^\alpha t),\qquad \lambda>0,$$

send every smooth solution to a solution of the **same** equation for every $\lambda$. Matching the time derivative with the first spatial derivative requires $\alpha=1$, whereas matching it with the third spatial derivative requires $\alpha=3$. The amplitude exponent affects all three terms equally.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): hold the other coordinate fixed when differentiating a time or space slice; the third derivative is taken three times in space.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): apply the real one-variable chain rule on each slice. The factors of $\lambda$ are $\lambda^{\beta+\alpha}$ for time, $\lambda^{\beta+1}$ for transport, and $\lambda^{\beta+3}$ for dispersion. The two spatial derivatives do not satisfy an additional fixed linear relation for all solutions. For example, $x+t$ and $(x+t)^3+6t$ are solutions with $(u_x,u_{xxx})=(1,0)$ and $(0,6)$ at the origin, so a fixed $\lambda\neq1$ would need both $\lambda^\alpha=\lambda$ and $\lambda^\alpha=\lambda^3$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 3.B, Example 3.B.3, p. 117. The dilation is introduced in Example 3.B.1 on p. 116; Example 3.B.2 on p. 117 treats the pure third-order equation.
- Pinned mathlib4: [`iteratedDeriv_comp_const_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean#L399-L401), the one-variable derivative factor under linear rescaling, not a classification of PDE symmetries.
