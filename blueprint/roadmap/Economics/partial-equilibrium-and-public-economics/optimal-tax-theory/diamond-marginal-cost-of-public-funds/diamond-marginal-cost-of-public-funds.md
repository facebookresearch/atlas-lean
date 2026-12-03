# Diamond social marginal value of income and the marginal cost of public funds

A *linear-tax economy with a public good* consists of the following. A mass $N > 0$ of individuals is indexed by
skill $n$ in an interval $\mathcal{N} = [\underline{n}, \overline{n}]$ (with $\overline{n} = \infty$
allowed), distributed with density $f$ and cumulative distribution function $F$, $\int_{\mathcal N} dF = 1$.
Individual $n$ has a twice continuously differentiable, strictly quasi-concave utility $u(c, l, G, n)$ of
consumption $c$, labor $l$ and the level $G$ of a public good, with $u_c > 0$, $-u_l > 0$ and $u_G > 0$, and
consumption and leisure are normal goods. The government sets a linear tax rate $t$ on earnings $z = n l$ and a
non-individualized lump-sum transfer $g$; individual $n$ maximizes $u$ subject to $c = (1 - t) n l + g$, which
gives the labor supply $l(n) = l(t, g, G, n)$, earnings $z(n) = n\,l(n)$, indirect utility
$v(t, g, G, n)$ and private marginal utility of income $\lambda(n) = \partial v / \partial g$.

Given a number $\eta > 0$, the social value of a unit of public resources (in the source, the multiplier of the government budget
constraint in its optimal-tax problem; the definitions below agree with the source's when $\eta$ is that multiplier):

- the *Diamond social marginal value of income* of individual $n$ is

    $$\alpha(n) = \lambda(n) + \eta\, t\, n\, \frac{\partial l(n)}{\partial g},$$

    the welfare gain from a unit of income for $n$ including the tax revenue its income effect on labor supply
    changes;

- when $\int_{\mathcal N} \alpha(n)\,dF(n) \ne 0$, the *marginal cost of public funds* is $\mathrm{MCF} = \eta \big/ \int_{\mathcal N} \alpha(n)\,dF(n)$,
  the value of a unit of public funds relative to the average value of a unit of private income.

(The source's definition also allows a linear consumption tax, which is normalized to zero here.)

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Bas Jacobs, "The marginal cost of public funds is one at the optimal tax system", *International Tax and Public Finance* 25(4) (2018), 883–912, <https://doi.org/10.1007/s10797-017-9481-0>, Sections 2.1–2.2 (the model) and Section 3.1, Definitions 1 and 2, with the consumption tax set to
  zero. The condition $\int \alpha\,dF \ne 0$ is added so that the ratio is defined.
