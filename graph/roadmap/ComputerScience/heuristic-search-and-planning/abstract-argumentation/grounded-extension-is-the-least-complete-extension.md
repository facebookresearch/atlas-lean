# The grounded extension is the least complete extension

Let $\mathrm{AF}$ be an [argumentation framework](abstract-argumentation-framework.md) with [characteristic function](characteristic-function-of-an-argumentation-framework.md) $F_{\mathrm{AF}}$. The *grounded extension* $\mathrm{GE}_{\mathrm{AF}}$ is the least fixed point of $F_{\mathrm{AF}}$. It is the least, with respect to set inclusion, of the [complete extensions](complete-extensions-are-the-fixed-points-of-the-characteristic-function.md) of $\mathrm{AF}$.

Skeptical acceptance is a fixed-point construction: start from the unattacked arguments, add everything they defend, and repeat. The characteristic function of a framework is monotone, its least fixed point is the grounded extension, and the fixed points that are conflict-free, the complete extensions, sit between the grounded extension and the preferred ones.

In the exchange $i_1\leftrightarrow a\leftarrow i_2$: $F(\emptyset)=\{i_2\}$, $F^2(\emptyset)=\{i_1,i_2\}=F^3(\emptyset)$, so the grounded extension is $\{i_1,i_2\}$, which is also the only preferred extension.

## Remarks

The source's claims beyond the statement above. On the grounded semantics: "In general, the intersection of all preferred extensions does not coincide with the grounded extension." (Remark 26.) On the Nixon diamond: "From AF = (AR, attacks) with AR = {A, B}, and attacks = {(A, B), (B, A)}, it follows immediately that the grounded extension is empty, i.e. a skeptical reasoner will not include anything." (Example 22.)

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [The characteristic function of an argumentation framework is monotone](characteristic-function-of-an-argumentation-framework.md)
- [Complete extensions are the fixed points of the characteristic function](complete-extensions-are-the-fixed-points-of-the-characteristic-function.md)

## Proof depends on

- [The least fixed point of a monotone map on a complete lattice](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](existence-of-preferred-extensions.md)
- [Preferred extensions are complete extensions](preferred-extensions-are-complete-extensions.md)

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.2: Definition 20 (grounded extension), Examples 21 and 22, Theorem 25(2) (proved there as "Obvious"), Remark 26.
