# Linear credibility premium

The linear credibility premium is the best affine predictor of a risk's unknown mean claim from its own claims history in mean square; it mixes the individual sample mean with the collective mean through a credibility factor.

**Setting.** A random risk parameter $\Theta$ is given. The claims $X_1,\dots,X_n$ ($n\ge 1$) are square integrable under the joint law and i.i.d. conditional on $\Theta$ with $\mu(\Theta)=E[X_j\mid\Theta]$ and $\sigma^2(\Theta)=\operatorname{Var}(X_j\mid\Theta)$. The structural parameters are $m=E[\mu(\Theta)]$, $s^2=E[\sigma^2(\Theta)]$ and $a=\operatorname{Var}(\mu(\Theta))$, with $na+s^2>0$.

**Definition (linear credibility premium).** The linear credibility premium is the affine function $c_0+\sum_{j=1}^n c_jX_j$ minimizing $E\big[(\mu(\Theta)-c_0-\sum_{j=1}^n c_jX_j)^2\big]$ over $(c_0,\dots,c_n)\in\mathbb{R}^{n+1}$. It equals

$$
P^{\mathrm{cred}}=Z\,\overline{X}+(1-Z)\,m,\qquad Z=\frac{na}{na+s^2},
$$

where $\overline{X}=n^{-1}\sum_{j=1}^n X_j$. If $a=0$ then $Z=0$; if $s^2=0<a$ then $Z=1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Bühlmann, Experience rating and credibility, ASTIN Bulletin 4 (1967)
- Related record on exact credibility: [W. S. Jewell, Credible Means are exact Bayesian for Exponential Families, ASTIN Bulletin 8 (1974) 77–90](https://doi.org/10.1017/s0515036100009193)
