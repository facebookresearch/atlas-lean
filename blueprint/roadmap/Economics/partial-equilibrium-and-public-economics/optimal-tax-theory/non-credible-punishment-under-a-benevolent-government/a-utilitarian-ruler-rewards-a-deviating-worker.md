# A utilitarian ruler rewards a deviating worker

Let $n \ge 2$ agents have utility $u(c - \chi_i)$ from consumption $c$, where $u \colon \mathbb{R} \to \mathbb{R}$ is differentiable, strictly increasing and strictly concave, and
$\chi_i \ge 0$ is agent $i$'s cost of effort. Suppose agent $i'$ supplies labour $l' > 0$ at effort cost $\chi_{i'} = \chi(l') < l'$ while every other agent supplies none
($\chi_i = 0$ for $i \ne i'$), and output equals total labour $l'$. A utilitarian ruler divides the output to maximize $\sum_i u(c_i - \chi_i)$ subject to $\sum_i c_i = l'$. Then
the unique maximizer is

$$c_i = \frac{l' - \chi(l')}{n} \quad (i \ne i'), \qquad c_{i'} = \frac{l' - \chi(l')}{n} + \chi(l'),$$

and the deviating agent obtains $u\big((l' - \chi(l'))/n\big) > u(0)$, his utility when everyone supplies no labour and consumes nothing.

## Depends on

None: the statement uses only real functions and finite sums.

## Proof depends on

- [Finite Jensen inequality for concave functions](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 5, Example 1 (two types, the disabled type with no labour, linear output, a fully benevolent government with $a = 1$, and a
  deviation $l' > 0$ in the punishment phase in which all agents supply no labour and consume nothing). The page states the allocation step and its
  conclusion for a single deviating agent among $n$; the example's use of it, that the punishment is not sequentially rational for a benevolent
  government, is not stated as a separate result. The page states the condition $\chi(l') < l'$ explicitly.
  Version read: the publisher-typeset article (footer "© 2009 The Review of Economic Studies Limited", running head "MIRRLEES TAXATION AND POLITICAL ECONOMY").
