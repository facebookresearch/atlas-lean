# Divisor formula for the sum of element orders of a cyclic group

For every positive integer $n$,

$$
\psi(C_n)=\sum_{d\mid n}d\,\varphi(d),
$$

where the sum ranges over the positive divisors of $n$ and $\varphi$ is Euler's totient function. For $n=1$, this is $1=1\cdot\varphi(1)$.

Partition the elements of $C_n$ by their orders: for each divisor $d$ of $n$, exactly $\varphi(d)$ elements have order $d$.

## Depends on

- [Sum of element orders](sum-of-element-orders.md)

## Proof depends on

- [Elements of a given order in a finite cyclic group](../counts-of-elements-of-each-order/cyclic-order-count.md)

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), Lemma 1.2(1),(4), with the cyclic order-counting identity; the displayed divisor sum is its elementary counting form.
