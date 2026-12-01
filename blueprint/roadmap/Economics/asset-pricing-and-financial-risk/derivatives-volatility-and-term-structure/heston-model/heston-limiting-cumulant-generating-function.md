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
\Lambda(p) = \frac{y_0\,p}{\sigma\bigl(\bar\rho\cot(\sigma\bar\rho p/2) - \rho\bigr)} .
$$

Its Fenchel–Legendre transform is $\Lambda^*(x) = \sup_{p \in (p_-, p_+)}\{px - \Lambda(p)\}$ for real $x$.

## Depends on

- [Heston model](heston-model.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Section 2: definitions (2.2)–(2.4). The properties of $\Lambda$, $\Lambda^*$ and the maximizer $p^*$ that the source states there, citing Forde and Jacquier (2009), are not recorded here. The source's Remark 2.1 identifies $\Lambda$ as the small-time limit of the rescaled cumulant generating function of $X_t - x_0$, a result it attributes to earlier work of Forde and Jacquier; that identification is left off this page.
