# Continuity of the shadow of an atom

Let $\delta = \alpha \delta_x$ with $0 < \alpha < 1$. On the probability measures $\nu$ with finite first moment for which the [shadow](the-shadow-of-a-measure.md) $S^\nu(\delta)$ exists, the map $\nu \mapsto S^\nu(\delta)$ satisfies $W(S^\nu(\delta), S^{\hat\nu}(\delta)) \le 2 W(\nu, \hat\nu)$ for the [transport metric](transport-metric-on-finite-measures.md) $W$; in particular it is continuous.

## Depends on

- [The shadow of a measure](the-shadow-of-a-measure.md)
- [A transport metric on finite measures with finite first moment](transport-metric-on-finite-measures.md)

## Proof depends on

- [The shadow of an atom](the-shadow-of-an-atom.md)
- [A transport metric on finite measures with finite first moment](transport-metric-on-finite-measures.md)

## Proof

Write $\nu_s = (G_\nu)_\# \lambda|_{[s, s + \alpha]}$ and $B(s, \nu)$ for its barycenter, and likewise for $\hat\nu$; all these slices have mass $\alpha$. Testing the [transport metric](transport-metric-on-finite-measures.md) with $f(y) = \pm y$ gives $|B(s, \nu) - B(s, \hat\nu)| \le \alpha^{-1} W(\nu_s, \hat\nu_s)$. By the quantile representation of $W$, $W(\nu_r, \nu_s) = \int_0^\alpha |G_\nu(r + u) - G_\nu(s + u)|\,du$, and since $G_\nu$ is nondecreasing the integrand has constant sign, so $W(\nu_r, \nu_s) = \alpha |B(r, \nu) - B(s, \nu)|$; and

$$W(\nu_s, \hat\nu_s) = \int_s^{s + \alpha} |G_\nu - G_{\hat\nu}| \le \|G_\nu - G_{\hat\nu}\|_{L^1} = W(\nu, \hat\nu).$$

By [the shadow of an atom](the-shadow-of-an-atom.md), $S^\nu(\delta) = \nu_r$ and $S^{\hat\nu}(\delta) = \hat\nu_s$ for some $r, s$ with $B(r, \nu) = B(s, \hat\nu) = x$. Hence

$$W(S^\nu(\delta), S^{\hat\nu}(\delta)) \le W(\nu_r, \nu_s) + W(\nu_s, \hat\nu_s) = \alpha |B(s, \hat\nu) - B(s, \nu)| + W(\nu_s, \hat\nu_s) \le 2 W(\nu_s, \hat\nu_s) \le 2 W(\nu, \hat\nu).$$

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, the estimates before Lemma 4.10 and Lemma 4.10 with its proof.
