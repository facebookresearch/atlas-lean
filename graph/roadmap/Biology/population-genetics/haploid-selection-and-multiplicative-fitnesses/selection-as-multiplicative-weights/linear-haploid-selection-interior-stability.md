# Interior stability under linear frequency-dependent haploid selection

**Theorem (Felsenstein, § II.12, equations (II-140) and (II-142)–(II-145)).** Let $t$ and $s$ be real parameters with $0<t<s$ and $s-t<1$. If $p\in[0,1]$ is the frequency of the first of two haploid types, give the two types fitness weights $1+t-sp$ and $1$, respectively. Multiplying the frequencies by these weights and normalizing gives the one-generation map

$$F(p)=\frac{p(1+t-sp)}{1+p(t-sp)}.$$

The interior fixed point $p_*=t/s$ is locally asymptotically stable, with multiplier

$$F'(p_*)=1-\frac{t}{s}(s-t)\in(0,1).$$

## Depends on

- [Selection map](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)

## Expansion

The change in frequency is

$$F(p)-p=\frac{p(1-p)(t-sp)}{1+p(t-sp)}.$$

At $p_*$ the factor $t-sp$ vanishes and the denominator is $1$. Differentiation there gives $F'(p_*)-1=-s p_*(1-p_*)=-\frac{t}{s}(s-t)$. Both $t/s$ and $s-t$ lie in $(0,1)$, so the multiplier is positive and strictly less than one. This satisfies the discrete stability criterion (II-144).

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics* (2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, § II.12, pp. 118–120, equations (II-140) and (II-142)–(II-145).
