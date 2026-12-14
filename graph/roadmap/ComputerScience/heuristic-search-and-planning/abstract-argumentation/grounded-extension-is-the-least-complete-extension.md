# The grounded extension is the least complete extension

Let $\mathrm{AF}$ be an [argumentation framework](abstract-argumentation-framework.md) with [characteristic function](characteristic-function-of-an-argumentation-framework.md) $F_{\mathrm{AF}}$. The *grounded extension* $\mathrm{GE}_{\mathrm{AF}}$ is the least fixed point of $F_{\mathrm{AF}}$. It is the least, with respect to set inclusion, of the [complete extensions](complete-extensions-are-the-fixed-points-of-the-characteristic-function.md) of $\mathrm{AF}$.

Iterate the monotone characteristic function from the empty set. The first step gives the unattacked arguments. At successor stages apply the function again; at limit ordinals take the union of all earlier stages. The iteration stabilizes at the grounded extension, the least conflict-free fixed point.

In the exchange $i_1\leftrightarrow a\leftarrow i_2$: $F(\emptyset)=\{i_2\}$, $F^2(\emptyset)=\{i_1,i_2\}=F^3(\emptyset)$, so the grounded extension is $\{i_1,i_2\}$, which is also the only preferred extension.

## Remarks

The intersection of the preferred extensions can be larger than the grounded set (Dung, Remark 26). In the two-way attack example neither argument is grounded (Example 22).

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [The characteristic function of an argumentation framework is monotone](characteristic-function-of-an-argumentation-framework.md)
- [Complete extensions are the conflict-free fixed points of the characteristic function](complete-extensions-are-the-fixed-points-of-the-characteristic-function.md)

## Proof depends on

- [The least fixed point of a monotone map on a complete lattice](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)
- [Fundamental lemma of abstract argumentation](fundamental-lemma-of-abstract-argumentation.md)
- [Every argumentation framework has a preferred extension](argumentation-frameworks-have-preferred-extensions.md)
- [Stable extensions: their characterization, and stable implies preferred](stable-extensions-are-preferred-extensions.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Preferred extensions are complete extensions](preferred-extensions-are-complete-extensions.md)

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.2: Definition 20 (grounded extension), Examples 21 and 22, Theorem 25(2), Remark 26.
