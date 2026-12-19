# Global Newton price flow

The global Newton flow uses the Jacobian to move prices while keeping nonzero reduced excess demand on a fixed ray. Its magnitude decreases where $\lambda>0$ and increases where $\lambda<0$; the adjugate version is defined even at singular Jacobians.

**Setting.** Fix good $\ell$ as numeraire, $p=(q,1)$ with $q\in\mathbb{R}^{n}_{++}$, $n=\ell-1$, and let $f(q)$ be the first $n$ components of $z(q,1)$. By Walras' law, $f(q)=0$ if and only if $z(q,1)=0$. Assume $f$ is $C^2$ on an open set $U\subseteq\mathbb{R}^n_{++}$.

**Definition (global Newton flow).** Given a continuous $\lambda:U\to\mathbb{R}$, a global Newton path is a $C^1$ curve $q(t)$ in $U$ with

$$
Df(q)\,\dot q=-\lambda(q)\,f(q).
$$

The canonical choice is $\lambda=\sigma\det Df$ with a fixed sign $\sigma\in\{-1,1\}$, giving the everywhere defined system

$$
\dot q=-\sigma\,\mathrm{adj}\big(Df(q)\big)\,f(q),
$$

where $\mathrm{adj}$ is the adjugate matrix, so that $Df\,\mathrm{adj}(Df)=\det(Df)\,I$.

**Ray property.** Along any path, $\frac{d}{dt}f(q(t))=-\lambda(q(t))f(q(t))$, hence

$$
f(q(t))=\exp\Big(-\int_0^t\lambda(q(s))\,ds\Big)f(q(0)),
$$

so $f(q(t))$ stays on the open ray through $f(q(0))$; paths are pieces of the curves $f^{-1}(\{cf(q(0)):c>0\})$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Smale, S. (1976). A convergent process of price adjustment and global Newton methods. Journal of Mathematical Economics 3, 107-120.](https://doi.org/10.1016/0304-4068(76)90019-7)
