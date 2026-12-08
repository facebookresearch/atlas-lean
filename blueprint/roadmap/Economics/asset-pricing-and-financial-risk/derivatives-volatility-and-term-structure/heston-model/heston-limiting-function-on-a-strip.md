# The Heston limiting function on a vertical strip

For the parameters of the [limiting cumulant generating function](heston-limiting-cumulant-generating-function.md) of the Heston model, write
$\rho = \cos\varphi$ and $\bar\rho = \sin\varphi$ with $\varphi \in (0, \pi)$, and $c = \sigma\bar\rho/2$; then $(p_-, p_+) = ((\varphi - \pi)/c,\ \varphi/c)$. Let
$S = \{w \in \mathbb{C} : \mathrm{Re}\,w \in (p_-, p_+)\}$. Then:

1. the function $\Lambda(w)$ $= \dfrac{y_0}{\sigma}\,\dfrac{w\sin(cw)}{\sin(\varphi - cw)}$ for $w \ne 0$, $\Lambda(0) = 0$, is holomorphic on $S$, agrees with $\Lambda$ on $(p_-, p_+)$, and equals
   $\dfrac{y_0w}{\sigma(\bar\rho\cot(cw) - \rho)}$ for $w \in S \setminus \{0\}$;
2. for $p \in (p_-, p_+)$ and $q \in \mathbb{R}$, $\mathrm{Re}\,\Lambda(p + iq) = \dfrac{y_0M_p(q)}{\sigma N_p(q)}$, where, with $\alpha = p\bar\rho\sigma$,

    $$
    M_p(q) = p(\rho\cos\alpha + \bar\rho\sin\alpha) - p\rho\cosh(q\bar\rho\sigma) - q\bar\rho\sinh(q\bar\rho\sigma)
    $$

    and

$$
N_p(q) = \cosh(q\bar\rho\sigma) + (1 - 2\rho^2)\cos\alpha - 2\rho\bar\rho\sin\alpha,
$$

and $N_p(q) > 0$.

## Depends on

- [Limiting cumulant generating function of the Heston model](heston-limiting-cumulant-generating-function.md)

## Proof depends on

None among the pages here.

The endpoints: from (2.2),
$\arctan(\bar\rho/\rho) = \varphi$ for $\rho > 0$ and $\varphi - \pi$ for $\rho < 0$, which gives $p_\pm$ as stated in all three cases. Item 1: $\sin(\varphi - cw) = 0$
only for real $cw \in \varphi + \pi\mathbb Z$, and no such $w$ has real part in the open interval $(p_-, p_+)$; $\sin(cw)/w$ extends holomorphically through $0$.
For $w \in S \setminus \{0\}$, $\sin(cw) = 0$ would need real $cw \in \pi\mathbb Z \cap (\varphi - \pi, \varphi) = \{0\}$, so $\sin(cw) \ne 0$, and
$\bar\rho\cot(cw) - \rho = \sin(\varphi - cw)/\sin(cw)$ by the sine subtraction formula. Item 2: with $w = p + iq$,
$|\sin(\varphi - cw)|^2$ $= \tfrac12\bigl(\cosh(2cq) - \cos(2\varphi - 2cp)\bigr)$ $= \tfrac12N_p(q)$, using $\cos 2\varphi = 2\rho^2 - 1$ and $\sin 2\varphi = 2\rho\bar\rho$; and

$$
\sin(cw)\sin(\varphi - c\bar w) = \tfrac12\bigl(\cos(2cp - \varphi) - \cos\varphi\cosh(2cq) + i\sin\varphi\sinh(2cq)\bigr),
$$

whose product with $w$ has real part
$\tfrac12M_p(q)$. Finally $N_p(0) = 1 - \cos(2\varphi - \alpha) > 0$ because $2\varphi - \alpha = 2(\varphi - cp) \in (0, 2\pi)$, and $N_p$ is increasing in $|q|$.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, (2.2) and (2.3) (the endpoints and $\Lambda$ on $(p_-, p_+)$), (6.6) and the text at (6.11) (the strip and the analyticity used there), and the proof of Lemma 6.4 (the formula for the real part, with $N(0) > 0$ and $N'(q) > 0$ for $q > 0$). Read in the authors' accepted manuscript (King's College London repository).
