# Star network economy

Let $\mathcal E$ be a [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy-and-influence-vector.md) with $n$ sectors and labor share $\alpha \in (0,1)$, in which sector $1$ is the only input supplier of every sector: $w_{i1} = 1$ and $w_{ij} = 0$ for $j \ne 1$, for every $i$.

**Theorem.** The influence vector is

$$v = \frac{\alpha}{n}\, \mathbf 1 + (1 - \alpha)\, e_1,$$

where $e_1$ is the first unit vector. In particular $1 - \alpha \le \|v\|_2 \le 1$ for every $n$.

**Proof.** Write $M = W^{\top}$. Its first row is $\mathbf 1^{\top}$ and its other rows are zero, so $M = e_1 \mathbf 1^{\top}$ and $M^2 = e_1 (\mathbf 1^{\top} e_1) \mathbf 1^{\top} = M$. With $c = 1 - \alpha \in (0, 1)$,

$$(I - cM)\Bigl(I + \frac{c}{1 - c} M\Bigr) = I + \frac{c}{1-c} M - cM - \frac{c^2}{1 - c} M = I.$$

So $[I - (1 - \alpha) W^{\top}]^{-1} = I + \frac{1-\alpha}{\alpha} M$. Since $M\mathbf 1 = n e_1$,

$$v = \frac{\alpha}{n}\Bigl(\mathbf 1 + \frac{1-\alpha}{\alpha}\, n e_1\Bigr) = \frac{\alpha}{n}\mathbf 1 + (1-\alpha) e_1.$$

For the bounds:

- $\|v\|_2 \ge |v_1| \ge 1 - \alpha$;
- $v \ge 0$ with $\sum_i v_i = \alpha + (1 - \alpha) = 1$, so $\|v\|_2 \le \|v\|_1 = 1$. ∎

So the Euclidean norm of the influence vector stays bounded away from zero as $n$ grows.

## Depends on

- [Cobb–Douglas input–output economy and its influence vector](cobb-douglas-input-output-economy-and-influence-vector.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Example 1 and its continuations (Figure 2), pp. 1980–1981, 1988 and 1990–1991.
