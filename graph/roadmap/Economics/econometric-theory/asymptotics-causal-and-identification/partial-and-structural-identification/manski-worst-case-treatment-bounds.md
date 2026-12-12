# Manski worst-case bounds on treatment effects

Manski showed that with bounded outcomes and no assumption on selection into treatment, the data still bound mean potential outcomes, and the sharp bounds on the average treatment effect have width equal to the outcome range and always contain zero.

**Setting.** Binary treatment $D$ with $p=\Pr(D=1)\in(0,1)$, potential outcomes $Y(0),Y(1)$ taking values in $[y_0,y_1]$ with $-\infty<y_0<y_1<\infty$, observed $Y=Y(D)$. Nothing is assumed about the joint law of $(Y(0),Y(1),D)$.

**Theorem (Manski 1990).** The sharp identified set for $\mathbb{E}[Y(1)]$ is

$$
\Big[\mathbb{E}[Y\mid D=1]\,p+y_0(1-p),\ \mathbb{E}[Y\mid D=1]\,p+y_1(1-p)\Big],
$$

and symmetrically for $\mathbb{E}[Y(0)]$ with the roles of $D=1$ and $D=0$ exchanged. The sharp identified set for $\mathbb{E}[Y(1)-Y(0)]$ is the interval with endpoints

$$
p\big(\mathbb{E}[Y\mid D=1]-y_1\big)+(1-p)\big(y_0-\mathbb{E}[Y\mid D=0]\big)\quad\text{and}\quad p\big(\mathbb{E}[Y\mid D=1]-y_0\big)+(1-p)\big(y_1-\mathbb{E}[Y\mid D=0]\big),
$$

whose width is $y_1-y_0$ and which always contains $0$.

**Proof.** By iterated expectations $\mathbb{E}[Y(1)]=p\,\mathbb{E}[Y\mid D=1]+(1-p)\mathbb{E}[Y(1)\mid D=0]$, where the last term can be any value in $[y_0,y_1]$; endpoints are attained by degenerate counterfactuals and interior points by mixtures, giving sharpness.

## Depends on

- [Identified set and sharpness](identified-set-and-sharp-bounds.md)

## Proof depends on

None.

## Sources

- C. F. Manski, Nonparametric bounds on treatment effects, American Economic Review 80(2) (1990), Papers and Proceedings; original paper, cited without a link.
- [Related record: The ET Interview: Professor Charles Manski, Econometric Theory (2018), an interview discussing this result, not the original paper](https://doi.org/10.1017/s0266466618000075)
- [C. F. Manski, Partial Identification of Probability Distributions, Springer Series in Statistics (2003), monograph treatment of the worst-case bounds](https://doi.org/10.1007/b97478)
