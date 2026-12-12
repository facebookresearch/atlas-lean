
# Equilibrium values of the top hiring probability

Use the [constructed ladder](the-ladder-constructed-from-the-top-hiring-probability.md), with its gap $\Delta$ and its equilibrium pairs, and assume *Assumption 1*: with $\bar a$ the maximal queue length,

$$b \le y + \lambda_0 S - \frac{C\,\bigl[(r + \sigma) e^{a} + \lambda_0\bigr]}{e^{a} - 1 - a} \quad \text{at } a = \bar a - \ln(1 + \bar a), \qquad \frac{r + \sigma}{\lambda_1} > \frac{f(\bar a)}{\bar a}.$$

Then:

1. for every $h^*$ with $1 - (1 + \bar a) e^{-\bar a} \le h^* \le 1 - e^{-\bar a}$, there is an integer $M(h^*) \ge 1$ such that $\Delta(M, h^*) \ge 0$ for all $M \le M(h^*)$ and $\Delta(M, h^*) < 0$ for all $M \ge M(h^*) + 1$;
2. with $M^{**} = M\bigl(1 - (1 + \bar a) e^{-\bar a}\bigr) + 1$, an equilibrium pair exists if and only if $\Delta\bigl(M^{**}, 1 - e^{-\bar a}\bigr) \ge 0$;
3. every equilibrium pair $(M, h_M)$ has $M \in \{M^{**}, M^{**} + 1\}$.

## Depends on

- [The ladder constructed from the top hiring probability](the-ladder-constructed-from-the-top-hiring-probability.md)

## Proof depends on

- [The constructed ladder is monotone](the-constructed-ladder-is-monotone.md): a proof prerequisite.
- [The constructed ladder rises with the top hiring probability](the-constructed-ladder-rises-with-the-top-hiring-probability.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- [the monotonicity of the constructed ladder](the-constructed-ladder-is-monotone.md) and [its comparative statics](the-constructed-ladder-rises-with-the-top-hiring-probability.md) are proved (proof prerequisites);
- the source's argument in Appendix B is written out. It compares the gaps of ladders of different lengths with the same top rung through the sequence $\delta_i(m)$, which falls by at least $C/f(\bar a)$ per rung, and uses the first half of Assumption 1 for $\Delta(1, h^*) \ge 0$. Monotonicity of $\Delta(M, \cdot)$ in $h_M$ is then used for the existence criterion and the two possible lengths (proof obligation);
- the proof checks the source's use of the lower endpoint $1 - (1 + \bar a) e^{-\bar a}$, which (24) excludes, in the definition of $M^{**}$ (proof obligation).

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 4.3, Proposition 3 with (36) and (37), and its proof in Appendix B. Part 1 is stated here on the closed interval because the source applies $M(\cdot)$ at the lower endpoint. The source's further statement, that all equilibrium values of $h_M$ lie in an interval $[h_L, h_H]$, is not stated separately here.
