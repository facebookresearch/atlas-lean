# Differential variability decision rule

Let $Q$ be a Borel measure on $\mathbb R^2$, with coordinates $u$ and $v$.
In the test, $Q$ is the joint posterior probability law of the two
[residual over-dispersions](residual-overdispersion.md) for a gene, and $u-v$
is their change. The rule itself is defined for any such measure, without
requiring finite mass or total mass one. Write $Q_{\mathbb R}(E)$ for the
real-valued mass of an event $E$: it is $Q(E)$ when that mass is finite and
$0$ when it is infinite.

Let $\psi_0,\alpha_R\in\mathbb R$ be the tolerance and threshold. Set
$\pi=Q_{\mathbb R}(\{(u,v):u-v>0\})$. The rule calls the gene differentially
variable exactly in the following cases:

- If $\psi_0\ne0$, then $Q_{\mathbb R}(\{(u,v):|u-v|>\psi_0\})>\alpha_R$.
- If $\psi_0=0$, then $2\max\{\pi,1-\pi\}-1>\alpha_R$.

Both comparisons are strict. The positive-tolerance and zero-tolerance
cases are the test used by Eling et al. At negative tolerance, the tail event
is all of $\mathbb R^2$, so the nonzero branch compares the real-valued total
mass to $\alpha_R$. The zero branch uses $1-\pi$ as written, whether or not
$Q$ assigns mass to ties. The threshold is an input to the rule.

## Related results

- [Poisson–gamma count law](count-kernel-real-singleton-eq-gamma.md), [mean–dispersion trend](trend.md), and [joint regression prior](joint-prior.md).
- [Trend hyperprior](trend-hyperprior.md) and [decomposition of the change in over-dispersion](logb-div-eq-mean-add-residual.md).
- [Tail branch](../is-differentially-variable-iff-of-ne-zer.md), [zero-tolerance branch](../is-differentially-variable-zero-iff.md), and [comparison of the two strict one-sided probabilities for laws without ties](../is-differentially-variable-zero-iff-abs.md).

## Remarks

The source's claims beyond the statement above. “In both cases, the posterior probability threshold $\alpha_R$ is chosen to control the expected false discovery rate (EFDR) (Newton et al., 2004). The default value for EFDR is set to 10%.” (STAR Methods, “Probabilistic Rule Associated to the Differential Test”, after Equation (35).)

“In the limiting case when $\psi_0=0$, the probability in Equation 34 is equal to 1 regardless of the information contained in the data.” (Same section, before Equation (35).) [At tolerance zero the tail probability is identically one](tail-prob-zero-eq-one.md) states this for probability laws without ties.

## Sources

- N. Eling, A. C. Richard, S. Richardson, J. C. Marioni, and C. A. Vallejos, "Correcting the mean-variance dependency for differential variability testing using single-cell RNA sequencing data", *Cell Systems* 7(3) (2018), 284–294.e12, <https://doi.org/10.1016/j.cels.2018.06.011>, STAR Methods, "Probabilistic Rule Associated to the Differential Test", Equations (34)–(35). The arbitrary-measure and negative-tolerance cases are extensions of the rule stated in the paper.
