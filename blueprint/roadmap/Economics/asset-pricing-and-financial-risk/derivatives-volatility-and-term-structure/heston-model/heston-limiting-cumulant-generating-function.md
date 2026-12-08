# Limiting cumulant generating function of the Heston model

For the parameters of the [Heston model](heston-model.md), with $\bar\rho = \sqrt{1 - \rho^2}$, define $p_- < 0 < p_+$ by

$$
p_- = \frac{2}{\sigma\bar\rho}\arctan\frac{\bar\rho}{\rho}\,\mathbb 1_{\{\rho<0\}} - \frac{\pi}{\sigma}\,\mathbb 1_{\{\rho=0\}} + \frac{2}{\sigma\bar\rho}\Bigl(\arctan\frac{\bar\rho}{\rho} - \pi\Bigr)\mathbb 1_{\{\rho>0\}},
$$

$$
p_+ = \frac{2}{\sigma\bar\rho}\Bigl(\arctan\frac{\bar\rho}{\rho} + \pi\Bigr)\mathbb 1_{\{\rho<0\}} + \frac{\pi}{\sigma}\,\mathbb 1_{\{\rho=0\}} + \frac{2}{\sigma\bar\rho}\arctan\frac{\bar\rho}{\rho}\,\mathbb 1_{\{\rho>0\}},
$$

and $\Lambda : (p_-, p_+) \to \mathbb{R}$ by

$$
\Lambda(p) = \frac{y_0\,p}{\sigma\bigl(\bar\rho\cot(\sigma\bar\rho p/2) - \rho\bigr)}\quad (p \ne 0),\qquad \Lambda(0) = 0,
$$

the value at $p = 0$, where the cotangent is undefined, being the limit of the expression as $p \to 0$. Its Fenchel–Legendre transform
$\Lambda^*(x) = \sup_{p \in (p_-, p_+)}\{px - \Lambda(p)\}$, $x \in \mathbb{R}$, is the [Fenchel conjugate](../../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md) of the function on $\mathbb{R}$ equal to
$\Lambda$ on $(p_-, p_+)$ and to $+\infty$ elsewhere, with the linear functional $p \mapsto px$ identified with $x$. The source's Remark 2.1 states,
citing Forde and Jacquier, that $\Lambda(p) = \lim_{t \to 0} t\log E\bigl[e^{p(X_t - x_0)/t}\bigr]$ for all $p \in (p_-, p_+)$, which is why $\Lambda$ is called the
limiting cumulant generating function; that limit is not proved on this page.

## Depends on

- [Heston model](heston-model.md)
- [Fenchel conjugate](../../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Section 2: definitions (2.2)–(2.4), the value $\Lambda(0) = 0$ stated after (2.3), and Remark 2.1. The properties of $\Lambda$, $\Lambda^*$ and the maximizer $p^*$ that the source states there, citing Forde and Jacquier (2009), are not recorded here.
