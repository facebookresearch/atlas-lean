# Local circle submeans characterize extended-real subharmonicity

Let $U\subseteq\mathbb C$ be open and $u:U\to[-\infty,\infty)$ upper semicontinuous. Then $u$ is subharmonic if and only if every $p\in U$ has a radius $R_p>0$ with $\Delta_{R_p}(p)\subseteq U$ such that for every $0<r<R_p$,

$$u(p)\le\frac1{2\pi}\int_{-\pi}^{\pi}u(p+re^{i\theta})\,d\theta.$$

The integral may be taken as the upper Darboux integral or as the extended Lebesgue integral; it is not assigned zero when the circle mean is $-\infty$. For a subharmonic function every radius $R_p$ with that open disc in $U$ works for the tests at $r<R_p$.

## Depends on

- [Extended-real subharmonic comparison on an open plane set](harmonic-majorants-on-closed-discs.md)
- [Upper Darboux integral for bounded-above interval data](upper-darboux-integral.md)
- [Open unit disc](../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)

## Proof depends on

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): upper-approximate the circle data by continuous majorants and use their harmonic extensions.
- [Mean-value property of harmonic functions, and its converse](../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): use the forward planar circle equality for the harmonic majorant, not a twice differentiable converse for the upper-semicontinuous data.

## Expansion

Attach the approximation by continuous majorants also when the upper integral is minus infinity, and the closest-to-the-boundary maximum argument for the converse in Theorem 7.4.3, pp. 189–190.

## Related topics

- [Sub-mean-value inequality](../subharmonic-functions/le-circle-average.md): the continuous finite-valued submean theorem does not give the extended-real converse.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.4.1, Theorem 7.4.3 and its upper Darboux proof, pp. 189–190.
