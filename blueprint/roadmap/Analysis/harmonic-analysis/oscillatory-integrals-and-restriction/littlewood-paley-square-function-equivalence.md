# Littlewood–Paley square function equivalence in $L^p$

For every dimension $d \ge 1$ and exponent $1 < p < \infty$, the $L^p(\mathbb{R}^d)$ norm of a function is comparable to the $L^p(\mathbb{R}^d)$ norm of its Littlewood–Paley square function $Sf$.

Let $d \ge 1$, let $\varphi \in C_c^\infty(\mathbb{R}^d)$ define a Littlewood–Paley partition of unity with projections $\dot{P}_j$ and square function $S$, and let $1 < p < \infty$. Then there exist positive constants $c_{d,p,\varphi}$ and $C_{d,p,\varphi}$ depending only on $d$, $p$, and $\varphi$ such that for every $f \in L^p(\mathbb{R}^d)$,

$$c_{d,p,\varphi} \|f\|_{L^p(\mathbb{R}^d)} \le \|Sf\|_{L^p(\mathbb{R}^d)} \le C_{d,p,\varphi} \|f\|_{L^p(\mathbb{R}^d)}.$$

Here the upper bound extends continuously from $\mathcal{S}(\mathbb{R}^d)$ to $L^p(\mathbb{R}^d)$. The upper bound fails at both endpoints $p = 1$ and $p = \infty$, and the lower bound fails at $p = \infty$ (constant functions have $Sf = 0$), whereas the $L^1$ lower bound holds via the Hardy-space $H^1$ characterization.

In the proof, the $p = 2$ case follows from Plancherel's identity and the finite overlap of the supports of $\varphi(2^{-j}\cdot)$. For $1 < p < \infty$, Rademacher randomization reduces the upper bound to $\ell^2$-valued Calderón–Zygmund singular integral bounds (via the Calderón–Zygmund decomposition and Marcinkiewicz interpolation), and the lower bound follows by $L^p$–$L^{p'}$ duality and the identity $\sum_j \widetilde{P}_j \dot{P}_j = I$ for fattened projections $\widetilde{P}_j$.

## Depends on

- [Littlewood–Paley dyadic projections and square function](littlewood-paley-projections.md)

## Proof depends on

- [Littlewood–Paley dyadic projections and square function](littlewood-paley-projections.md)
- [Calderón–Zygmund decomposition, dyadic form](../real-variable-methods/dyadic-maximal-function/calderon-zygmund.md)
- [Dyadic maximal function](../real-variable-methods/dyadic-maximal-function/dyadic-maximal-function.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton University Press (1970), Ch. IV, §5, Theorem 5, [DOI: 10.1515/9781400883882](https://doi.org/10.1515/9781400883882).
- L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249 (2014), Theorem 6.2.2, [DOI: 10.1007/978-1-4939-1194-3](https://doi.org/10.1007/978-1-4939-1194-3).
