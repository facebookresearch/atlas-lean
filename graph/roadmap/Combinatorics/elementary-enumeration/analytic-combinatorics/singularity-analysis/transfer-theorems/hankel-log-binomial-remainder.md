# Uniform binomial remainder for the scaled Hankel logarithm

Fix $b\in\mathbb C$ and an integer $J\ge 0$. There are a constant $C>0$ and an integer $N\ge 3$, depending only on $b$ and $J$, such that for every integer $n\ge N$ and every $t\in\mathbb C\setminus[0,\infty)$ with $1\le |t|\le (\log n)^2$, the quantity $u=\operatorname{Log}(-t)/\log n$ satisfies $|u|\le 1/2$ and

$$
\left|(1-u)^b-\sum_{j=0}^{J}\binom{b}{j}(-u)^j\right|\le C|u|^{J+1}.
$$

Here $\log n$ is the real natural logarithm, $\operatorname{Log}$ is the principal complex logarithm, and $(1-u)^b=\exp(b\operatorname{Log}(1-u))$. Set $\binom{b}{0}=1$ and $\binom{b}{j}=b(b-1)\cdots(b-j+1)/j!$ for integers $j\ge 1$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, Analytic Combinatorics, 1st ed., Cambridge University Press (2009), ISBN 978-0-521-89806-5, https://ac.cs.princeton.edu/home/AC.pdf, §VI.2, proof of Theorem VI.2, p. 385, and the uniform truncation argument following Eq. (20), p. 383.
