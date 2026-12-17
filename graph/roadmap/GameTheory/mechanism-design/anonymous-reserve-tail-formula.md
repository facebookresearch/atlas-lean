# Revenue at a fixed anonymous reserve

Let $n\ge 2$ be an integer and let $n$ buyers have independent nonnegative real values for a single item. Write $X_{(1)}$ and $X_{(2)}$ for the largest and second-largest values, counting ties with multiplicity. For a finite reserve $r\ge 0$, let $R(r)$ be the expected revenue of the second-price auction that treats a value equal to $r$ as eligible. Then

$$
R(r)=r\Pr(X_{(1)}\ge r)+\int_r^\infty \Pr(X_{(2)}>x)\,dx.
$$

The identity holds in the extended nonnegative reals. In particular, an atom at the reserve is included in the first probability.

## Depends on

- [The second-price auction with anonymous reserve `ρ`](single-parameter-auctions/anonymous-reserve.md)

## Proof depends on

None.

## Sources

- Yaonan Jin, Pinyan Lu, Zhihao Gavin Tang and Tao Xiao, *Tight Revenue Gaps among Simple Mechanisms*, SIAM Journal on Computing, doi:10.1137/19M126178X; arXiv:1804.00480v2 (2020), §4, Lemma 7, p. 13 (attributed there to Cesa-Bianchi et al.).
