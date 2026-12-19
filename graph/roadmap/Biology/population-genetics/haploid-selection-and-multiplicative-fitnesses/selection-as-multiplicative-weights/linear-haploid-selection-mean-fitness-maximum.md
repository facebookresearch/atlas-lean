# Mean fitness peaks at half the stable frequency in the linear haploid model

**Theorem (Felsenstein, § II.12, equations (II-146)–(II-149)).** Let $t$ and $s$ be real parameters with $0<t<s$ and $s-t<1$. In the two-type haploid model with fitness weights $1+t-sp$ and $1$ at first-type frequency $p\in[0,1]$, let $p_*=t/s$ be the stable interior fixed point. The mean fitness at frequency $p$ is

$$\bar w(p)=p(1+t-sp)+(1-p).$$

On $[0,1]$ it has a unique maximum at $p=p_*/2$, where its value is $1+t^2/(4s)$. At the stable frequency $p_*$, its value is only $1$.

## Depends on

- [Interior stability under linear frequency-dependent haploid selection](linear-haploid-selection-interior-stability.md)

## Expansion

At $p_*$ the two fitness weights both equal $1$, so their mean is $1$. The mean at general $p$ is the quadratic $1+tp-sp^2$. Its derivative $t-2sp$ vanishes at $t/(2s)$, which lies in $(0,1)$. The coefficient $-s$ is negative, so this is the unique maximizer. Substitution gives $1+t^2/(4s)$.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics* (2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, § II.12, pp. 120–121, equations (II-146)–(II-149) and the paragraph following (II-149).
