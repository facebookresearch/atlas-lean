# A complex power of $1-z$ is bounded by its real-exponent power on the transfer contour

Let $r>1$, $0<\theta<\pi/2$ and $A\ge0$. For an integer $n$ with $1/n<r-1$, let $\gamma=\gamma_1\cup\gamma_2\cup\gamma_3\cup\gamma_4$ be the contour made of the inner circle $\gamma_1=\{z:|z-1|=1/n,\ |\arg(z-1)|\ge\theta\}$, the line segments $\gamma_2=\{z:1/n\le|z-1|,\ |z|\le r,\ \arg(z-1)=\theta\}$ and $\gamma_4=\{z:1/n\le|z-1|,\ |z|\le r,\ \arg(z-1)=-\theta\}$, and the outer circle $\gamma_3=\{z:|z|=r,\ |\arg(z-1)|\ge\theta\}$. Use the principal power $(1-z)^{-\alpha}$ on $\gamma$. There is a constant $\lambda_1>0$, independent of $n$, such that for every $\alpha\in\mathbb C$ with $|\alpha|\le A$ and every $z$ on $\gamma$,

$$
\left|(1-z)^{-\alpha}\right|\le\lambda_1\left|1-z\right|^{-\operatorname{Re}\alpha}.
$$

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof depends on

None.

## Proof outline

Write $\alpha=\sigma+i\tau$ and $z=1+t/n$. Then $(1-z)^{-\alpha}=(1-z)^{-\sigma}(-t/n)^{-i\tau}$ with $|\tau|\le A$, and as $t$ runs along the image of $\gamma$ its argument stays between $\theta$ and $2\pi-\theta$, so the second factor is bounded independently of $n$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.1, proof of Lemma IX.2, Eqs. (54)–(55), printed p. 668; §VI.3, the contour $\gamma$ of the proof of Theorem VI.3, Figure VI.6, printed pp. 390–391](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), entries for p. 668 on the contour pieces and on the argument of $t$, which "varies continuously between" $2\pi-\theta$ and $\theta$.
