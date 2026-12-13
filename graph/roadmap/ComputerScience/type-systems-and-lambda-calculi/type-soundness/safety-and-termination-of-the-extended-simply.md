# Termination of the call-by-value extended simply typed lambda calculus

Over a type of base types, consider the [intrinsically typed terms](../extended-simply-typed-lambda-calculus/intrinsically-typed-lambda-calculus-with-unit-pr/tm.md) of the simply typed lambda calculus extended with the unit type and $\langle\rangle$, binary products with pairing $\langle e_1, e_2 \rangle$ and projections, binary sums with injections and case analysis, the booleans $\mathsf{tt}$ and $\mathsf{ff}$ with conditionals, and $\mathbf{let}$. Use the eager, left-to-right [call-by-value reduction](../extended-simply-typed-lambda-calculus/call-by-value-dynamics-for-the-extended-simply-t/step.md), in which pairs and injections are [values](../extended-simply-typed-lambda-calculus/call-by-value-dynamics-for-the-extended-simply-t/value.md) only when their components are values. Then every closed term [terminates](../extended-simply-typed-lambda-calculus/termination-of-the-extended-simply-typed-lambda/terminates.md): it reaches a value in finitely many call-by-value steps.

## Related topics

- [Progress for closed terms](../extended-simply-typed-lambda-calculus/call-by-value-dynamics-for-the-extended-simply-t/progress.md): every closed term of the extended calculus is either a value or reduces in one call-by-value step.

## Sources

- R. Harper, *Practical Foundations for Programming Languages*, 2nd ed., Cambridge University Press, 2016: the eager dynamics of functions, products, sums, booleans and $\mathbf{let}$, rules (5.4g,h), (8.5a–d), (10.2a–h), (11.2b–h) and (11.6a–e).
- J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press, 1989: Chapter 6 (strong normalization with products, Section 6.3.3) and Section 10.5 (strong normalization also holds with sums). The sources prove strong normalization; the termination of call-by-value evaluation for the calculus above is derived here.
